#define NOMINMAX

#include <QApplication>
#include <QWidget>
#include <QVBoxLayout>
#include <QHBoxLayout>
#include <QLabel>
#include <QLineEdit>
#include <QPushButton>
#include <QCheckBox>
#include <QTextEdit>
#include <QFileDialog>
#include <QMessageBox>
#include <QMetaObject>
#include <QClipboard>
#include <QEvent>
#include <QWheelEvent>
#include <QKeyEvent>
#include <QCloseEvent>
#include <QRegularExpression>
#include <QTimer>
#include <QDialog>
#include <QProgressBar>
#include <QDragEnterEvent>
#include <QDragMoveEvent>
#include <QDragLeaveEvent>
#include <QDropEvent>
#include <QMimeData>
#include <QUrl>
#include <QFileInfo>
#include <QSpinBox>
#include <QScrollArea>
#include <QByteArray>
#include <QPixmap>
#include <QImage>
#include <QResizeEvent>
#include <QFileIconProvider>
#include <QListWidget>
#include <QListWidgetItem>
#include <QFontMetrics>
#include <QSplitter>
#include <QPointer>

#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <string>
#include <thread>
#include <filesystem>
#include <random>
#include <atomic>
#include <set>
#include <numeric>
#include <algorithm>
#include <functional>
#include <chrono>
#include <mutex>
#include <memory>
#include <limits>
#include <new>
#include <cstdio>
#include <cctype>
#include <cmath>
#include <cstdint>

// OpenSSL Cryptography
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>
#include <openssl/kdf.h>
#include <openssl/buffer.h>
#include <openssl/core_names.h>
#include <openssl/hmac.h>

#ifdef _WIN32
#include <windows.h>
#include <io.h>
#endif

namespace fs = std::filesystem;

// ==========================================
// 1. HARDWARE MEMORY ARMOR, RAII & SCRUBBING
// ==========================================
static void SecureScrubMemory(void* ptr, std::size_t size) {
    if (!ptr || size == 0) return;
#ifdef _WIN32
    SecureZeroMemory(ptr, size);
#else
    volatile unsigned char* p = static_cast<volatile unsigned char*>(ptr);
    while (size--) *p++ = 0;
#endif
}

template <typename T>
struct SecureAllocator {
    typedef T value_type;
    template <typename U> struct rebind { typedef SecureAllocator<U> other; };
    SecureAllocator() noexcept = default;
    template <typename U> SecureAllocator(const SecureAllocator<U>&) noexcept {}

    T* allocate(std::size_t n) {
        if (n > (std::numeric_limits<std::size_t>::max)() / sizeof(T))
            throw std::bad_alloc();
        T* ptr = static_cast<T*>(malloc(n * sizeof(T)));
        if (!ptr) throw std::bad_alloc();
#ifdef _WIN32
        VirtualLock(ptr, n * sizeof(T));
#endif
        return ptr;
    }

    void deallocate(T* ptr, std::size_t n) noexcept {
        if (ptr) {
            SecureScrubMemory(ptr, n * sizeof(T));
#ifdef _WIN32
            VirtualUnlock(ptr, n * sizeof(T));
#endif
            free(ptr);
        }
    }
};

template <typename T, typename U>
bool operator==(const SecureAllocator<T>&, const SecureAllocator<U>&) noexcept { return true; }

template <typename T, typename U>
bool operator!=(const SecureAllocator<T>&, const SecureAllocator<U>&) noexcept { return false; }

using SecureString = std::basic_string<char, std::char_traits<char>, SecureAllocator<char>>;
using SecureBytes  = std::vector<uint8_t, SecureAllocator<uint8_t>>;
using SecureU16Vec = std::vector<char16_t, SecureAllocator<char16_t>>;

struct EvpCipherCtxDeleter { void operator()(EVP_CIPHER_CTX* p) const { if (p) EVP_CIPHER_CTX_free(p); } };
struct EvpMdCtxDeleter     { void operator()(EVP_MD_CTX* p)     const { if (p) EVP_MD_CTX_free(p); } };
struct EvpKdfDeleter       { void operator()(EVP_KDF* p)        const { if (p) EVP_KDF_free(p); } };
struct EvpKdfCtxDeleter    { void operator()(EVP_KDF_CTX* p)    const { if (p) EVP_KDF_CTX_free(p); } };

using EvpCipherCtxPtr = std::unique_ptr<EVP_CIPHER_CTX, EvpCipherCtxDeleter>;
using EvpMdCtxPtr     = std::unique_ptr<EVP_MD_CTX, EvpMdCtxDeleter>;
using EvpKdfPtr       = std::unique_ptr<EVP_KDF, EvpKdfDeleter>;
using EvpKdfCtxPtr    = std::unique_ptr<EVP_KDF_CTX, EvpKdfCtxDeleter>;

static std::mt19937 MakeSeededPrng(const uint8_t* key32) {
    uint32_t words[8];
    for (int i = 0; i < 8; ++i) {
        const uint8_t* b = key32 + i * 4;
        words[i] = (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
    }
    std::seed_seq seq(std::begin(words), std::end(words));
    std::mt19937 prng(seq);
    SecureScrubMemory(words, sizeof(words));
    return prng;
}

static SecureString Utf16ToSecureUtf8(const SecureU16Vec& units) {
    SecureString out;
    out.reserve(units.size() * 2);
    for (size_t i = 0; i < units.size(); ++i) {
        uint32_t cp = units[i];
        if (cp >= 0xD800 && cp <= 0xDBFF && i + 1 < units.size()) {
            uint32_t low = units[i + 1];
            if (low >= 0xDC00 && low <= 0xDFFF) {
                cp = 0x10000 + (((cp - 0xD800) << 10) | (low - 0xDC00));
                ++i;
            }
        }
        if (cp < 0x80) {
            out.push_back(static_cast<char>(cp));
        } else if (cp < 0x800) {
            out.push_back(static_cast<char>(0xC0 | (cp >> 6)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        } else if (cp < 0x10000) {
            out.push_back(static_cast<char>(0xE0 | (cp >> 12)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        } else {
            out.push_back(static_cast<char>(0xF0 | (cp >> 18)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
            out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
        }
    }
    return out;
}

// ==========================================
// 2. BASE64, HEX & PASSPHRASE VALIDATION
// ==========================================
static const char base64_url_alphabet[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

static std::string Base64UrlEncode(const std::vector<uint8_t>& in) {
    std::string out;
    int val = 0, valb = -6;
    for (uint8_t c : in) {
        val = (val << 8) + c;
        valb += 8;
        while (valb >= 0) {
            out.push_back(base64_url_alphabet[(val >> valb) & 0x3F]);
            valb -= 6;
        }
    }
    if (valb > -6) out.push_back(base64_url_alphabet[((val << 8) >> (valb + 8)) & 0x3F]);
    while (out.size() % 4) out.push_back('=');
    return out;
}

static std::vector<uint8_t> Base64UrlDecode(const std::string& in) {
    std::vector<uint8_t> out;
    std::vector<int> T(256, -1);
    for (int i = 0; i < 64; i++) T[(unsigned char)base64_url_alphabet[i]] = i;
    int val = 0, valb = -8;
    for (unsigned char c : in) {
        if (T[c] == -1) continue;
        val = (val << 6) + T[c];
        valb += 6;
        if (valb >= 0) {
            out.push_back(uint8_t((val >> valb) & 0xFF));
            valb -= 8;
        }
    }
    return out;
}

static std::string HexEncode(const std::vector<uint8_t>& data) {
    static const char* hex = "0123456789abcdef";
    std::string out;
    out.reserve(data.size() * 2);
    for (uint8_t b : data) {
        out.push_back(hex[b >> 4]);
        out.push_back(hex[b & 0xF]);
    }
    return out;
}

static bool HexDecode(const std::string& hex, std::vector<uint8_t>& out) {
    if (hex.size() % 2 != 0) return false;
    out.clear();
    out.reserve(hex.size() / 2);
    auto nib = [](char c) -> int {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return c - 'a' + 10;
        if (c >= 'A' && c <= 'F') return c - 'A' + 10;
        return -1;
    };
    for (size_t i = 0; i < hex.size(); i += 2) {
        int hi = nib(hex[i]), lo = nib(hex[i + 1]);
        if (hi < 0 || lo < 0) return false;
        out.push_back(static_cast<uint8_t>((hi << 4) | lo));
    }
    return true;
}

static bool DetectSpatialKeyboardWalk(const SecureString& pwd) {
    static const std::vector<std::string> rows = {
        "`1234567890-=", "qwertyuiop[]\\", "asdfghjkl;'", "zxcvbnm,./"
    };
    static const std::vector<std::string> diag = {
        "1qaz","2wsx","3edc","4rfv","5tgb","6yhn","7ujm","8ik,","9ol.","0p;/"
    };

    SecureString lower_pwd = pwd;
    for (char& ch : lower_pwd) {
        ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    }

    for (const auto& row : rows) {
        std::string rev_row(row.rbegin(), row.rend());
        for (size_t i = 0; i + 4 <= row.size(); i++) {
            if (lower_pwd.find(row.c_str() + i, 0, 4) != SecureString::npos) return true;
            if (lower_pwd.find(rev_row.c_str() + i, 0, 4) != SecureString::npos) return true;
        }
    }
    for (const auto& d : diag) {
        std::string rev_d(d.rbegin(), d.rend());
        if (lower_pwd.find(d.c_str(), 0, d.size()) != SecureString::npos) return true;
        if (lower_pwd.find(rev_d.c_str(), 0, rev_d.size()) != SecureString::npos) return true;
    }
    return false;
}

static bool IsPassphraseWeak(const SecureString& pwd) {
    if (pwd.length() < 16) return true;

    std::set<unsigned char> uniqueChars;
    for (char c : pwd) uniqueChars.insert(static_cast<unsigned char>(c));
    if (uniqueChars.size() < 8) return true;

    if (DetectSpatialKeyboardWalk(pwd)) return true;

    int max_seq = 1, current_seq = 1;
    for (size_t i = 1; i < pwd.length(); i++) {
        if (pwd[i] == pwd[i - 1] + 1 || pwd[i] == pwd[i - 1] - 1) {
            current_seq++;
            if (current_seq > max_seq) max_seq = current_seq;
        } else {
            current_seq = 1;
        }
    }
    if (max_seq >= 5) return true;

    size_t len = pwd.length();
    for (size_t sub_len = 1; sub_len <= len / 2; sub_len++) {
        if (len % sub_len == 0) {
            bool allMatch = true;
            for (size_t pos = sub_len; pos < len; pos++) {
                if (pwd[pos] != pwd[pos % sub_len]) { allMatch = false; break; }
            }
            if (allMatch) return true;
        }
    }

    int hasLower = 0, hasUpper = 0, hasDigit = 0, hasSymbol = 0;
    for (char ch : pwd) {
        unsigned char c = static_cast<unsigned char>(ch);
        if (std::islower(c)) hasLower = 1;
        else if (std::isupper(c)) hasUpper = 1;
        else if (std::isdigit(c)) hasDigit = 1;
        else hasSymbol = 1;
    }
    int charset = (hasLower ? 26 : 0) + (hasUpper ? 26 : 0) + (hasDigit ? 10 : 0) + (hasSymbol ? 32 : 0);
    if (charset == 0) return true;

    double raw_bits = (double)pwd.length() * std::log2((double)charset);
    double unique_ratio = (double)uniqueChars.size() / (double)pwd.length();
    double entropy_bits = raw_bits * (0.5 + 0.5 * unique_ratio);
    return entropy_bits < 90.0;
}

// ==========================================
// 3. HKDF-SHA256 (RFC 5869)
// ==========================================
static SecureBytes HKDF_SHA256(const SecureBytes& ikm,
                               const std::vector<uint8_t>& salt,
                               const std::string& info,
                               size_t out_len) {
    static const uint8_t zero_salt[32] = {0};
    const uint8_t* salt_ptr = salt.empty() ? zero_salt : salt.data();
    int salt_len = salt.empty() ? 32 : (int)salt.size();

    unsigned int prk_len = 32;
    SecureBytes prk(32);
    if (!HMAC(EVP_sha256(), salt_ptr, salt_len, ikm.data(), ikm.size(), prk.data(), &prk_len)) {
        throw std::runtime_error("HKDF extract failed.");
    }

    SecureBytes okm(out_len);
    SecureBytes T;
    int counter = 1;
    size_t offset = 0;
    while (offset < out_len) {
        SecureBytes hmac_input;
        hmac_input.reserve(T.size() + info.size() + 1);
        hmac_input.insert(hmac_input.end(), T.begin(), T.end());
        hmac_input.insert(hmac_input.end(), info.begin(), info.end());
        hmac_input.push_back((uint8_t)counter);

        unsigned int tlen = 32;
        SecureBytes T_new(32);
        if (!HMAC(EVP_sha256(), prk.data(), (int)prk.size(),
                  hmac_input.data(), hmac_input.size(), T_new.data(), &tlen)) {
            throw std::runtime_error("HKDF expand failed.");
        }
        T = std::move(T_new);
        size_t copy = std::min((size_t)32, out_len - offset);
        std::copy(T.begin(), T.begin() + copy, okm.begin() + offset);
        offset += copy;
        counter++;
    }
    return okm;
}

// ==========================================
// 4. CORE CRYPTOGRAPHIC ENGINE
// ==========================================
static uint32_t PeekQCompressedSize(const QByteArray& compData) {
    if (compData.size() < 4) return 0;
    const uint8_t* p = (const uint8_t*)compData.constData();
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}
static const uint32_t MAX_DECOMPRESSED_CHUNK = 16 * 1024 * 1024;

enum CipherType { CIPHER_AES_256_GCM = 0, CIPHER_CHACHA20_POLY1305 = 1 };

class EnervoEngine {
private:
    SecureString master_passphrase;
    bool is_armed = false;
    std::atomic<int> active_tasks{0};

    static void WriteUint32(std::vector<uint8_t>& buf, uint32_t val) {
        buf.push_back(val & 0xFF);
        buf.push_back((val >> 8) & 0xFF);
        buf.push_back((val >> 16) & 0xFF);
        buf.push_back((val >> 24) & 0xFF);
    }

    static void AppendUint32(SecureString& buf, uint32_t val) {
        buf.push_back(static_cast<char>(val & 0xFF));
        buf.push_back(static_cast<char>((val >> 8) & 0xFF));
        buf.push_back(static_cast<char>((val >> 16) & 0xFF));
        buf.push_back(static_cast<char>((val >> 24) & 0xFF));
    }

    static uint32_t ReadUint32(const uint8_t* buf) {
        return (uint32_t)buf[0] | ((uint32_t)buf[1] << 8) | ((uint32_t)buf[2] << 16) | ((uint32_t)buf[3] << 24);
    }

    void ValidateKdfParameters(uint32_t mem_cost, uint32_t iter, uint32_t lanes) {
        if (mem_cost < 8192 || mem_cost > 262144 || iter < 1 || iter > 10 || lanes < 1 || lanes > 16) {
            throw std::runtime_error("Rejected: Invalid KDF parameters in payload.");
        }
    }

    bool DeriveKey(const SecureString& pass, const std::vector<uint8_t>& salt,
                   uint32_t memory_cost, uint32_t iterations, uint32_t lanes,
                   SecureBytes& out_key) {
        ValidateKdfParameters(memory_cost, iterations, lanes);
        EvpKdfPtr kdf(EVP_KDF_fetch(NULL, "ARGON2ID", NULL));
        if (!kdf) throw std::runtime_error("Argon2id KDF unavailable (need OpenSSL 3.x with argon2 provider).");
        EvpKdfCtxPtr kctx(EVP_KDF_CTX_new(kdf.get()));
        if (!kctx) throw std::runtime_error("Failed to create KDF context.");

        OSSL_PARAM params[6];
        params[0] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_PASSWORD, (void*)pass.data(), pass.size());
        params[1] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, (void*)salt.data(), salt.size());
        params[2] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ITER, &iterations);
        params[3] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ARGON2_LANES, &lanes);
        params[4] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ARGON2_MEMCOST, &memory_cost);
        params[5] = OSSL_PARAM_construct_end();
        out_key.resize(32);
        return EVP_KDF_derive(kctx.get(), out_key.data(), out_key.size(), params) == 1;
    }

    void HandleState(std::shared_ptr<std::atomic<int>> state) {
        if (!state) return;
        if (state->load() == 2) throw std::runtime_error("CANCELLED");
        while (state->load() == 1) {
            std::this_thread::sleep_for(std::chrono::milliseconds(100));
            if (state->load() == 2) throw std::runtime_error("CANCELLED");
        }
    }

    static std::pair<std::vector<uint8_t>, std::vector<uint8_t>>
    AEADEncryptRaw(const std::vector<uint8_t>& plaintext,
                   const SecureBytes& key,
                   const std::vector<uint8_t>& nonce,
                   CipherType cipher,
                   const std::vector<uint8_t>& aad) {
        const EVP_CIPHER* c = (cipher == CIPHER_CHACHA20_POLY1305)
                                  ? EVP_chacha20_poly1305() : EVP_aes_256_gcm();
        EvpCipherCtxPtr ctx(EVP_CIPHER_CTX_new());
        if (!ctx) throw std::runtime_error("Cipher ctx alloc failed.");
        if (!EVP_EncryptInit_ex(ctx.get(), c, NULL, NULL, NULL)) throw std::runtime_error("EncryptInit failed.");
        if (!EVP_EncryptInit_ex(ctx.get(), NULL, NULL, key.data(), nonce.data())) throw std::runtime_error("EncryptInit key/nonce failed.");

        int len = 0;
        if (!aad.empty()) {
            if (!EVP_EncryptUpdate(ctx.get(), NULL, &len, aad.data(), (int)aad.size()))
                throw std::runtime_error("AAD update failed.");
        }
        std::vector<uint8_t> ct(plaintext.size() + 32);
        if (!plaintext.empty()) {
            if (!EVP_EncryptUpdate(ctx.get(), ct.data(), &len, plaintext.data(), (int)plaintext.size()))
                throw std::runtime_error("EncryptUpdate failed.");
        }
        int total = len;
        if (!EVP_EncryptFinal_ex(ctx.get(), ct.data() + total, &len))
            throw std::runtime_error("EncryptFinal failed.");
        total += len;
        ct.resize((size_t)total);

        std::vector<uint8_t> tag(16);
        if (!EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG, 16, tag.data()))
            throw std::runtime_error("Get tag failed.");
        return {ct, tag};
    }

    static std::vector<uint8_t>
    AEADDecryptRaw(const std::vector<uint8_t>& ct,
                   const std::vector<uint8_t>& tag,
                   const SecureBytes& key,
                   const std::vector<uint8_t>& nonce,
                   CipherType cipher,
                   const std::vector<uint8_t>& aad) {
        const EVP_CIPHER* c = (cipher == CIPHER_CHACHA20_POLY1305)
                                  ? EVP_chacha20_poly1305() : EVP_aes_256_gcm();
        EvpCipherCtxPtr ctx(EVP_CIPHER_CTX_new());
        if (!ctx) throw std::runtime_error("Cipher ctx alloc failed.");
        if (!EVP_DecryptInit_ex(ctx.get(), c, NULL, NULL, NULL)) throw std::runtime_error("DecryptInit failed.");
        if (!EVP_DecryptInit_ex(ctx.get(), NULL, NULL, key.data(), nonce.data())) throw std::runtime_error("DecryptInit key/nonce failed.");

        int len = 0;
        if (!aad.empty()) {
            if (!EVP_DecryptUpdate(ctx.get(), NULL, &len, aad.data(), (int)aad.size()))
                throw std::runtime_error("AAD update failed.");
        }
        std::vector<uint8_t> pt(ct.size() + 32);
        if (!ct.empty()) {
            if (!EVP_DecryptUpdate(ctx.get(), pt.data(), &len, ct.data(), (int)ct.size()))
                throw std::runtime_error("DecryptUpdate failed.");
        }
        int total = len;
        if (!EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG, 16, (void*)tag.data()))
            throw std::runtime_error("Set tag failed.");
        int ret = EVP_DecryptFinal_ex(ctx.get(), pt.data() + total, &len);
        if (ret <= 0) throw std::runtime_error("AEAD authentication failed. Wrong passphrase or corrupted data.");
        total += len;
        pt.resize((size_t)total);
        return pt;
    }

public:
    void ArmSystem(const SecureString& pass) {
        if (!master_passphrase.empty()) SecureScrubMemory(&master_passphrase[0], master_passphrase.capacity());
        master_passphrase = pass;
        is_armed = true;
    }

    void DisarmSystem() {
        if (!master_passphrase.empty()) SecureScrubMemory(&master_passphrase[0], master_passphrase.capacity());
        master_passphrase.clear();
        is_armed = false;
    }

    bool IsArmed() const { return is_armed; }
    void TaskStart() { active_tasks++; }
    void TaskEnd() { active_tasks--; }
    bool IsBusy() const { return active_tasks.load() > 0; }

    // Argon2id + HKDF salted manifest signing key (prevents offline GPU cracking of master passphrase)
    SecureBytes DeriveManifestKey(const std::vector<uint8_t>& salt) {
        SecureBytes base_key;
        if (!DeriveKey(master_passphrase, salt, 65536, 3, 4, base_key))
            throw std::runtime_error("Manifest key derivation failed.");
        return HKDF_SHA256(base_key, salt, "ENERVO_MANIFEST_HMAC_v3", 32);
    }

    // ---------- SINGLE-CIPHER MEMORY ----------
    std::vector<uint8_t> CoreEncryptMemory(const std::vector<uint8_t>& raw_data,
                                           const SecureString& pass,
                                           CipherType cipher = CIPHER_AES_256_GCM) {
        std::vector<uint8_t> salt(16), nonce(12);
        if (RAND_bytes(salt.data(), 16) != 1 || RAND_bytes(nonce.data(), 12) != 1)
            throw std::runtime_error("CSPRNG failure: cannot generate fresh salt/nonce.");
        uint32_t mem_cost = 65536, iter = 3, lanes = 4;

        SecureBytes key;
        if (!DeriveKey(pass, salt, mem_cost, iter, lanes, key))
            throw std::runtime_error("Key derivation failed.");

        std::string magic = (cipher == CIPHER_CHACHA20_POLY1305)
                                ? std::string("ENRV\x04", 5) : std::string("ENRV\x02", 5);
        std::vector<uint8_t> header_data;
        header_data.insert(header_data.end(), magic.begin(), magic.end());
        WriteUint32(header_data, mem_cost);
        WriteUint32(header_data, iter);
        WriteUint32(header_data, lanes);
        header_data.insert(header_data.end(), salt.begin(), salt.end());
        header_data.insert(header_data.end(), nonce.begin(), nonce.end());

        auto enc = AEADEncryptRaw(raw_data, key, nonce, cipher, header_data);

        std::vector<uint8_t> final_payload = header_data;
        final_payload.insert(final_payload.end(), enc.first.begin(), enc.first.end());
        final_payload.insert(final_payload.end(), enc.second.begin(), enc.second.end());
        return final_payload;
    }

    std::vector<uint8_t> CoreEncryptMemory(const std::vector<uint8_t>& raw_data) {
        return CoreEncryptMemory(raw_data, master_passphrase, CIPHER_AES_256_GCM);
    }

    std::vector<uint8_t> CoreDecryptMemory(const std::vector<uint8_t>& encrypted_data,
                                           const SecureString& pass) {
        if (encrypted_data.size() < 49) throw std::runtime_error("Payload truncated.");
        std::string magic((const char*)encrypted_data.data(), 5);

        CipherType cipher;
        if (magic == std::string("ENRV\x04", 5)) cipher = CIPHER_CHACHA20_POLY1305;
        else if (magic == std::string("ENRV\x03", 5) ||
                 magic == std::string("ENRV\x02", 5) ||
                 magic == std::string("ENRV\x01", 5)) cipher = CIPHER_AES_256_GCM;
        else throw std::runtime_error("Unknown cipher container or invalid header.");

        uint32_t mem_cost = 65536, iter = 3, lanes = 4;
        size_t offset = 5;
        std::vector<uint8_t> header_data;
        header_data.insert(header_data.end(), magic.begin(), magic.end());

        if (magic == std::string("ENRV\x02", 5) || magic == std::string("ENRV\x03", 5) ||
            magic == std::string("ENRV\x04", 5)) {
            if (encrypted_data.size() < 61) throw std::runtime_error("Payload truncated.");
            mem_cost = ReadUint32(&encrypted_data[offset]); offset += 4;
            iter = ReadUint32(&encrypted_data[offset]); offset += 4;
            lanes = ReadUint32(&encrypted_data[offset]); offset += 4;
            ValidateKdfParameters(mem_cost, iter, lanes);
            header_data.insert(header_data.end(), encrypted_data.begin() + 5, encrypted_data.begin() + 17);
        }

        std::vector<uint8_t> salt(encrypted_data.begin() + offset, encrypted_data.begin() + offset + 16); offset += 16;
        std::vector<uint8_t> nonce(encrypted_data.begin() + offset, encrypted_data.begin() + offset + 12); offset += 12;
        header_data.insert(header_data.end(), salt.begin(), salt.end());
        header_data.insert(header_data.end(), nonce.begin(), nonce.end());

        std::vector<uint8_t> tag(encrypted_data.end() - 16, encrypted_data.end());
        std::vector<uint8_t> ciphertext(encrypted_data.begin() + offset, encrypted_data.end() - 16);

        SecureBytes key;
        if (!DeriveKey(pass, salt, mem_cost, iter, lanes, key))
            throw std::runtime_error("Key derivation failed.");

        return AEADDecryptRaw(ciphertext, tag, key, nonce, cipher, header_data);
    }

    std::vector<uint8_t> CoreDecryptMemory(const std::vector<uint8_t>& encrypted_data) {
        return CoreDecryptMemory(encrypted_data, master_passphrase);
    }

    // ---------- FILE DECRYPT-TO-MEMORY ----------
    SecureBytes DecryptFileToMemory(const std::string& in_path) {
        std::ifstream infile(in_path, std::ios::binary | std::ios::ate);
        if (!infile) throw std::runtime_error("Cannot open encrypted file.");
        std::streamsize total_size = infile.tellg();
        if (total_size < 49) throw std::runtime_error("File truncated or invalid.");
        infile.seekg(0, std::ios::beg);

        char magic_buf[5];
        infile.read(magic_buf, 5);
        if (infile.gcount() != 5) throw std::runtime_error("Failed to read file header.");
        std::string magic(magic_buf, 5);

        CipherType cipher = CIPHER_AES_256_GCM;
        bool is_compressed_v3 = false;
        if (magic == std::string("ENRV\x04", 5)) cipher = CIPHER_CHACHA20_POLY1305;
        else if (magic == std::string("ENRV\x03", 5)) { cipher = CIPHER_AES_256_GCM; is_compressed_v3 = true; }
        else if (magic == std::string("ENRV\x02", 5) || magic == std::string("ENRV\x01", 5)) cipher = CIPHER_AES_256_GCM;
        else throw std::runtime_error("Unknown cipher container or invalid header.");

        uint32_t mem_cost = 65536, iter = 3, lanes = 4;
        std::vector<uint8_t> header_data(magic.begin(), magic.end());

        if (magic == std::string("ENRV\x02", 5) || magic == std::string("ENRV\x03", 5) ||
            magic == std::string("ENRV\x04", 5)) {
            if (total_size < 61) throw std::runtime_error("Payload truncated.");
            uint8_t param_buf[12];
            infile.read((char*)param_buf, 12);
            if (infile.gcount() != 12) throw std::runtime_error("Failed to read KDF parameters.");
            header_data.insert(header_data.end(), param_buf, param_buf + 12);
            mem_cost = ReadUint32(param_buf);
            iter = ReadUint32(param_buf + 4);
            lanes = ReadUint32(param_buf + 8);
            ValidateKdfParameters(mem_cost, iter, lanes);
        }

        std::vector<uint8_t> salt(16), nonce(12);
        infile.read((char*)salt.data(), 16);
        infile.read((char*)nonce.data(), 12);
        if (!infile) throw std::runtime_error("Failed to read salt/nonce.");
        header_data.insert(header_data.end(), salt.begin(), salt.end());
        header_data.insert(header_data.end(), nonce.begin(), nonce.end());

        infile.seekg(-16, std::ios::end);
        std::vector<uint8_t> tag(16);
        infile.read((char*)tag.data(), 16);
        if (infile.gcount() != 16) throw std::runtime_error("Failed to read authentication tag.");

        infile.seekg((std::streamsize)header_data.size(), std::ios::beg);
        std::streamsize ciphertext_len = total_size - (std::streamsize)header_data.size() - 16;

        SecureBytes key;
        if (!DeriveKey(master_passphrase, salt, mem_cost, iter, lanes, key))
            throw std::runtime_error("Key derivation failed.");

        EvpCipherCtxPtr ctx(EVP_CIPHER_CTX_new());
        if (!ctx) throw std::runtime_error("Cipher ctx alloc failed.");
        const EVP_CIPHER* c = (cipher == CIPHER_CHACHA20_POLY1305) ? EVP_chacha20_poly1305() : EVP_aes_256_gcm();
        if (!EVP_DecryptInit_ex(ctx.get(), c, NULL, NULL, NULL) ||
            !EVP_DecryptInit_ex(ctx.get(), NULL, NULL, key.data(), nonce.data())) {
            throw std::runtime_error("DecryptInit failed.");
        }

        const size_t buffer_size = 1048576;
        SecureBytes in_buf(buffer_size);
        SecureBytes out_buf(buffer_size * 2 + 128);
        SecureBytes stream_accumulator;
        SecureBytes final_plaintext;

        int len = 0;
        if (!EVP_DecryptUpdate(ctx.get(), NULL, &len, header_data.data(), (int)header_data.size()))
            throw std::runtime_error("AAD update failed.");

        std::streamsize processed = 0;
        while (processed < ciphertext_len) {
            size_t chunk = (size_t)(std::min)((std::streamsize)buffer_size, ciphertext_len - processed);
            infile.read((char*)in_buf.data(), (std::streamsize)chunk);
            if (infile.gcount() != (std::streamsize)chunk || infile.bad())
                throw std::runtime_error("I/O read error while reading encrypted file.");
            if (!EVP_DecryptUpdate(ctx.get(), out_buf.data(), &len, in_buf.data(), (int)chunk))
                throw std::runtime_error("DecryptUpdate failed.");

            if (is_compressed_v3) {
                stream_accumulator.insert(stream_accumulator.end(), out_buf.data(), out_buf.data() + len);
                while (stream_accumulator.size() >= 5) {
                    uint8_t flag = stream_accumulator[0];
                    uint32_t c_size = ReadUint32(&stream_accumulator[1]);
                    if (stream_accumulator.size() < 5 + (size_t)c_size) break;
                    const char* data_ptr = (const char*)stream_accumulator.data() + 5;
                    if (flag == 1) {
                        QByteArray compData(data_ptr, (int)c_size);
                        uint32_t expected = PeekQCompressedSize(compData);
                        if (expected > MAX_DECOMPRESSED_CHUNK)
                            throw std::runtime_error("Rejected: Chunk claims an implausible decompressed size.");
                        QByteArray decompressed = qUncompress(compData);
                        if (expected > 0 && decompressed.isEmpty())
                            throw std::runtime_error("Decompression failed on chunk.");
                        final_plaintext.insert(final_plaintext.end(), decompressed.begin(), decompressed.end());
                    } else {
                        final_plaintext.insert(final_plaintext.end(), data_ptr, data_ptr + c_size);
                    }
                    stream_accumulator.erase(stream_accumulator.begin(), stream_accumulator.begin() + 5 + c_size);
                }
            } else {
                final_plaintext.insert(final_plaintext.end(), out_buf.data(), out_buf.data() + len);
            }
            processed += (std::streamsize)chunk;
        }

        if (!EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG, 16, tag.data()))
            throw std::runtime_error("Set tag failed.");
        int ret = EVP_DecryptFinal_ex(ctx.get(), out_buf.data(), &len);
        if (ret <= 0) throw std::runtime_error("Decryption failed. Wrong passphrase or corrupted data.");
        return final_plaintext;
    }

    // ---------- STREAM ENCRYPT ----------
    void StreamEncryptFile(const std::string& in_path, const std::string& out_path,
                           bool shred, bool compress,
                           std::function<void(size_t)> progress_cb = nullptr,
                           std::shared_ptr<std::atomic<int>> state = nullptr) {
        std::ifstream infile(in_path, std::ios::binary);
        if (!infile) throw std::runtime_error("Cannot open input file.");

        std::vector<uint8_t> salt(16), nonce(12);
        if (RAND_bytes(salt.data(), 16) != 1 || RAND_bytes(nonce.data(), 12) != 1)
            throw std::runtime_error("CSPRNG failure: cannot generate fresh salt/nonce.");

        uint32_t mem_cost = 65536, iter = 3, lanes = 4;
        SecureBytes key;
        if (!DeriveKey(master_passphrase, salt, mem_cost, iter, lanes, key))
            throw std::runtime_error("Key derivation failed.");
        HandleState(state);

        EvpCipherCtxPtr ctx(EVP_CIPHER_CTX_new());
        if (!ctx) throw std::runtime_error("Cipher ctx alloc failed.");
        if (!EVP_EncryptInit_ex(ctx.get(), EVP_aes_256_gcm(), NULL, NULL, NULL) ||
            !EVP_EncryptInit_ex(ctx.get(), NULL, NULL, key.data(), nonce.data())) {
            throw std::runtime_error("EncryptInit failed.");
        }

        std::ofstream outfile(out_path, std::ios::binary);
        if (!outfile) throw std::runtime_error("Cannot create output file.");

        const size_t buffer_size = 1048576;
        SecureBytes in_buf(buffer_size);
        SecureBytes enc_buf(buffer_size * 2 + 256);

        try {
            std::vector<uint8_t> header_data;
            std::string magic = compress ? std::string("ENRV\x03", 5) : std::string("ENRV\x02", 5);
            header_data.insert(header_data.end(), magic.begin(), magic.end());
            WriteUint32(header_data, mem_cost);
            WriteUint32(header_data, iter);
            WriteUint32(header_data, lanes);
            header_data.insert(header_data.end(), salt.begin(), salt.end());
            header_data.insert(header_data.end(), nonce.begin(), nonce.end());

            outfile.write((char*)header_data.data(), (std::streamsize)header_data.size());
            int len = 0;
            if (!EVP_EncryptUpdate(ctx.get(), NULL, &len, header_data.data(), (int)header_data.size()))
                throw std::runtime_error("AAD update failed.");

            while (infile.read((char*)in_buf.data(), (std::streamsize)buffer_size) || infile.gcount() > 0) {
                HandleState(state);
                int bytes_read = (int)infile.gcount();

                if (compress) {
                    QByteArray rawData((const char*)in_buf.data(), bytes_read);
                    QByteArray compressed = qCompress(rawData, 6);
                    if (compressed.size() < bytes_read) {
                        uint8_t flag = 1;
                        uint32_t c_size = (uint32_t)compressed.size();
                        std::vector<uint8_t> chunk_payload;
                        chunk_payload.reserve(5 + c_size);
                        chunk_payload.push_back(flag);
                        WriteUint32(chunk_payload, c_size);
                        chunk_payload.insert(chunk_payload.end(),
                                             (const uint8_t*)compressed.constData(),
                                             (const uint8_t*)compressed.constData() + c_size);
                        if (!EVP_EncryptUpdate(ctx.get(), enc_buf.data(), &len, chunk_payload.data(), (int)chunk_payload.size()))
                            throw std::runtime_error("EncryptUpdate failed.");
                        outfile.write((char*)enc_buf.data(), len);
                    } else {
                        uint8_t flag = 0;
                        uint32_t raw_size = (uint32_t)bytes_read;
                        std::vector<uint8_t> chunk_payload;
                        chunk_payload.reserve(5 + raw_size);
                        chunk_payload.push_back(flag);
                        WriteUint32(chunk_payload, raw_size);
                        chunk_payload.insert(chunk_payload.end(), in_buf.data(), in_buf.data() + bytes_read);
                        if (!EVP_EncryptUpdate(ctx.get(), enc_buf.data(), &len, chunk_payload.data(), (int)chunk_payload.size()))
                            throw std::runtime_error("EncryptUpdate failed.");
                        outfile.write((char*)enc_buf.data(), len);
                    }
                } else {
                    if (!EVP_EncryptUpdate(ctx.get(), enc_buf.data(), &len, in_buf.data(), bytes_read))
                        throw std::runtime_error("EncryptUpdate failed.");
                    outfile.write((char*)enc_buf.data(), len);
                }

                if (!outfile.good()) throw std::runtime_error("Disk write failed during encryption.");
                if (progress_cb) progress_cb((size_t)bytes_read);
            }

            if (infile.bad()) {
                throw std::runtime_error("I/O read error on source file. Original file preserved.");
            }

            if (!EVP_EncryptFinal_ex(ctx.get(), enc_buf.data(), &len))
                throw std::runtime_error("EncryptFinal failed.");
            outfile.write((char*)enc_buf.data(), len);

            std::vector<uint8_t> tag(16);
            if (!EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_GET_TAG, 16, tag.data()))
                throw std::runtime_error("Get tag failed.");
            outfile.write((char*)tag.data(), 16);

            outfile.flush();
            if (!outfile.good()) throw std::runtime_error("Disk write/flush failed. Original file preserved.");

            infile.close();
            outfile.close();
            ctx.reset();
        } catch (...) {
            infile.close();
            outfile.close();
            std::error_code ec;
            fs::remove(out_path, ec);
            throw;
        }

        // Encryption output is now verified on disk; shredding errors must NEVER delete out_path
        if (shred) {
            if (state && state->load() == 2) return;
            std::fstream shredder(in_path, std::ios::binary | std::ios::in | std::ios::out);
            if (shredder.is_open()) {
                shredder.seekp(0, std::ios::end);
                std::streampos size = shredder.tellp();
                std::vector<uint32_t> random_fill(1048576 / sizeof(uint32_t));
                uint8_t seed_bytes[32];
                if (RAND_bytes(seed_bytes, sizeof(seed_bytes)) != 1) {
                    throw std::runtime_error("CSPRNG failure during overwrite (encrypted output is intact).");
                }
                std::mt19937 shred_prng = MakeSeededPrng(seed_bytes);
                SecureScrubMemory(seed_bytes, sizeof(seed_bytes));

                for (int pass = 0; pass < 3; pass++) {
                    shredder.seekp(0, std::ios::beg);
                    std::streampos written = 0;
                    while (written < size) {
                        while (state && state->load() == 1) {
                            std::this_thread::sleep_for(std::chrono::milliseconds(100));
                        }
                        size_t chunk = (size - written > 1048576) ? 1048576 : (size_t)(size - written);
                        size_t dwords = chunk / sizeof(uint32_t);
                        for (size_t i = 0; i < dwords; ++i) random_fill[i] = shred_prng();
                        size_t remainder = chunk - dwords * sizeof(uint32_t);
                        shredder.write((char*)random_fill.data(), (std::streamsize)(dwords * sizeof(uint32_t)));
                        if (remainder) {
                            uint32_t extra = shred_prng();
                            shredder.write((char*)&extra, (std::streamsize)remainder);
                        }
                        written += (std::streampos)chunk;
                        if (progress_cb) progress_cb(chunk);
                    }
                    shredder.flush();
                }
                shredder.close();
            }
            std::error_code ec;
            fs::remove(in_path, ec);
        }
    }

    // ---------- STREAM DECRYPT (two-pass authenticated) ----------
    void StreamDecryptFile(const std::string& in_path, const std::string& out_path,
                           std::function<void(size_t)> progress_cb = nullptr,
                           std::shared_ptr<std::atomic<int>> state = nullptr) {
        std::ifstream infile(in_path, std::ios::binary | std::ios::ate);
        if (!infile) throw std::runtime_error("Cannot open encrypted file.");
        std::streamsize total_size = infile.tellg();
        if (total_size < 49) throw std::runtime_error("File truncated or invalid.");
        infile.seekg(0, std::ios::beg);

        char magic_buf[5];
        infile.read(magic_buf, 5);
        if (infile.gcount() != 5) throw std::runtime_error("Failed to read file header.");
        std::string magic(magic_buf, 5);

        CipherType cipher = CIPHER_AES_256_GCM;
        bool is_compressed_v3 = false;
        if (magic == std::string("ENRV\x04", 5)) cipher = CIPHER_CHACHA20_POLY1305;
        else if (magic == std::string("ENRV\x03", 5)) { cipher = CIPHER_AES_256_GCM; is_compressed_v3 = true; }
        else if (magic == std::string("ENRV\x02", 5) || magic == std::string("ENRV\x01", 5)) cipher = CIPHER_AES_256_GCM;
        else throw std::runtime_error("Unknown cipher container or invalid header.");

        uint32_t mem_cost = 65536, iter = 3, lanes = 4;
        std::vector<uint8_t> header_data(magic.begin(), magic.end());

        if (magic == std::string("ENRV\x02", 5) || magic == std::string("ENRV\x03", 5) ||
            magic == std::string("ENRV\x04", 5)) {
            if (total_size < 61) throw std::runtime_error("File truncated.");
            uint8_t param_buf[12];
            infile.read((char*)param_buf, 12);
            if (infile.gcount() != 12) throw std::runtime_error("Failed to read KDF parameters.");
            header_data.insert(header_data.end(), param_buf, param_buf + 12);
            mem_cost = ReadUint32(param_buf);
            iter = ReadUint32(param_buf + 4);
            lanes = ReadUint32(param_buf + 8);
            ValidateKdfParameters(mem_cost, iter, lanes);
        }

        std::vector<uint8_t> salt(16), nonce(12);
        infile.read((char*)salt.data(), 16);
        infile.read((char*)nonce.data(), 12);
        if (!infile) throw std::runtime_error("Failed to read salt/nonce.");
        header_data.insert(header_data.end(), salt.begin(), salt.end());
        header_data.insert(header_data.end(), nonce.begin(), nonce.end());

        infile.seekg(-16, std::ios::end);
        std::vector<uint8_t> tag(16);
        infile.read((char*)tag.data(), 16);
        if (infile.gcount() != 16) throw std::runtime_error("Failed to read authentication tag.");

        const std::streamsize ciphertext_start = (std::streamsize)header_data.size();
        const std::streamsize ciphertext_len = total_size - ciphertext_start - 16;

        SecureBytes key;
        if (!DeriveKey(master_passphrase, salt, mem_cost, iter, lanes, key))
            throw std::runtime_error("Key derivation failed.");
        HandleState(state);

        const EVP_CIPHER* c = (cipher == CIPHER_CHACHA20_POLY1305) ? EVP_chacha20_poly1305() : EVP_aes_256_gcm();

        // PASS 1: Verify AEAD authentication tag completely before writing a single plaintext byte to disk
        {
            std::ifstream vf(in_path, std::ios::binary);
            if (!vf) throw std::runtime_error("Cannot reopen encrypted file for authentication pass.");
            vf.seekg(ciphertext_start, std::ios::beg);

            EvpCipherCtxPtr vctx(EVP_CIPHER_CTX_new());
            if (!vctx) throw std::runtime_error("Cipher ctx alloc failed.");
            if (!EVP_DecryptInit_ex(vctx.get(), c, NULL, NULL, NULL) ||
                !EVP_DecryptInit_ex(vctx.get(), NULL, NULL, key.data(), nonce.data())) {
                throw std::runtime_error("Authentication pass init failed.");
            }
            int len = 0;
            if (!EVP_DecryptUpdate(vctx.get(), NULL, &len, header_data.data(), (int)header_data.size()))
                throw std::runtime_error("Authentication pass AAD failed.");

            SecureBytes in_scratch(1048576);
            SecureBytes out_scratch(1048576 + 64);
            std::streamsize remaining = ciphertext_len;
            while (remaining > 0) {
                HandleState(state);
                size_t chunk = (size_t)(std::min)((std::streamsize)in_scratch.size(), remaining);
                vf.read((char*)in_scratch.data(), (std::streamsize)chunk);
                if (vf.gcount() != (std::streamsize)chunk || vf.bad())
                    throw std::runtime_error("I/O read error during authentication pass.");
                if (!EVP_DecryptUpdate(vctx.get(), out_scratch.data(), &len, in_scratch.data(), (int)chunk))
                    throw std::runtime_error("Authentication check failed (update).");
                remaining -= (std::streamsize)chunk;
                if (progress_cb) progress_cb(chunk);
            }
            if (!EVP_CIPHER_CTX_ctrl(vctx.get(), EVP_CTRL_AEAD_SET_TAG, 16, tag.data()))
                throw std::runtime_error("Authentication check failed (tag set).");
            if (EVP_DecryptFinal_ex(vctx.get(), out_scratch.data(), &len) <= 0)
                throw std::runtime_error("Authentication failed. Wrong passphrase or corrupted data.");
        }

        // PASS 2: Decrypt authenticated ciphertext and write to disk
        infile.clear();
        infile.seekg(ciphertext_start, std::ios::beg);
        EvpCipherCtxPtr ctx(EVP_CIPHER_CTX_new());
        if (!ctx) throw std::runtime_error("Cipher ctx alloc failed.");
        if (!EVP_DecryptInit_ex(ctx.get(), c, NULL, NULL, NULL) ||
            !EVP_DecryptInit_ex(ctx.get(), NULL, NULL, key.data(), nonce.data())) {
            throw std::runtime_error("DecryptInit failed.");
        }
        int len = 0;
        if (!EVP_DecryptUpdate(ctx.get(), NULL, &len, header_data.data(), (int)header_data.size()))
            throw std::runtime_error("AAD update failed.");

        std::ofstream outfile(out_path, std::ios::binary);
        if (!outfile) throw std::runtime_error("Cannot write output file.");

        const size_t buffer_size = 1048576;
        SecureBytes in_buf(buffer_size);
        SecureBytes out_buf(buffer_size * 2 + 256);
        SecureBytes stream_accumulator;
        std::streamsize processed = 0;

        try {
            while (processed < ciphertext_len) {
                HandleState(state);
                size_t chunk = (size_t)(std::min)((std::streamsize)buffer_size, ciphertext_len - processed);
                infile.read((char*)in_buf.data(), (std::streamsize)chunk);
                if (infile.gcount() != (std::streamsize)chunk || infile.bad())
                    throw std::runtime_error("I/O read error during decryption pass.");
                if (!EVP_DecryptUpdate(ctx.get(), out_buf.data(), &len, in_buf.data(), (int)chunk))
                    throw std::runtime_error("DecryptUpdate failed.");

                if (is_compressed_v3) {
                    stream_accumulator.insert(stream_accumulator.end(), out_buf.data(), out_buf.data() + len);
                    while (stream_accumulator.size() >= 5) {
                        uint8_t flag = stream_accumulator[0];
                        uint32_t c_size = ReadUint32(&stream_accumulator[1]);
                        if (stream_accumulator.size() < 5 + (size_t)c_size) break;
                        const char* data_ptr = (const char*)stream_accumulator.data() + 5;
                        if (flag == 1) {
                            QByteArray compData(data_ptr, (int)c_size);
                            uint32_t expected = PeekQCompressedSize(compData);
                            if (expected > MAX_DECOMPRESSED_CHUNK)
                                throw std::runtime_error("Rejected: Chunk claims an implausible decompressed size.");
                            QByteArray decompressed = qUncompress(compData);
                            if (expected > 0 && decompressed.isEmpty())
                                throw std::runtime_error("Decompression failed on chunk.");
                            outfile.write(decompressed.constData(), decompressed.size());
                        } else {
                            outfile.write(data_ptr, (std::streamsize)c_size);
                        }
                        stream_accumulator.erase(stream_accumulator.begin(), stream_accumulator.begin() + 5 + c_size);
                    }
                } else {
                    outfile.write((char*)out_buf.data(), len);
                }
                if (!outfile.good()) throw std::runtime_error("Disk write error during decryption.");
                processed += (std::streamsize)chunk;
                if (progress_cb) progress_cb(chunk);
            }

            if (!EVP_CIPHER_CTX_ctrl(ctx.get(), EVP_CTRL_AEAD_SET_TAG, 16, tag.data()))
                throw std::runtime_error("Set tag failed.");
            if (EVP_DecryptFinal_ex(ctx.get(), out_buf.data(), &len) <= 0)
                throw std::runtime_error("Decryption failed (final).");
            outfile.flush();
            if (!outfile.good()) throw std::runtime_error("Disk flush failed.");
            outfile.close();
            infile.close();
        } catch (...) {
            infile.close();
            outfile.close();
            std::error_code ec;
            fs::remove(out_path, ec);
            throw;
        }
    }

    // ---------- ONION (Length-prefixed combined Argon2id + HKDF) ----------
    std::vector<uint8_t> OnionEncrypt(const std::vector<uint8_t>& plaintext,
                                      const std::vector<SecureString>& passwords,
                                      uint32_t mem_cost, uint32_t iter, uint32_t lanes) {
        if (passwords.size() < 2 || passwords.size() > 20) throw std::runtime_error("Invalid layer count.");
        int N = (int)passwords.size();

        std::vector<uint8_t> salt(16);
        if (RAND_bytes(salt.data(), 16) != 1) throw std::runtime_error("CSPRNG failure.");

        SecureString combined;
        AppendUint32(combined, (uint32_t)N);
        for (int i = 0; i < N; i++) {
            AppendUint32(combined, (uint32_t)passwords[i].size());
            combined.append(passwords[i]);
        }
        SecureBytes master_key;
        if (!DeriveKey(combined, salt, mem_cost, iter, lanes, master_key)) {
            throw std::runtime_error("Onion master key derivation failed.");
        }

        std::vector<uint8_t> current = plaintext;
        for (int i = 1; i <= N; i++) {
            CipherType cipher = ((i - 1) % 2 == 0) ? CIPHER_AES_256_GCM : CIPHER_CHACHA20_POLY1305;
            std::string info = "ENERVO_ONION_v2_LAYER_" + std::to_string(i) + "_OF_" + std::to_string(N);
            SecureBytes layer_key = HKDF_SHA256(master_key, salt, info, 32);

            std::vector<uint8_t> layer_nonce(12);
            if (RAND_bytes(layer_nonce.data(), 12) != 1) throw std::runtime_error("CSPRNG failure (nonce).");

            std::string magic = (cipher == CIPHER_AES_256_GCM) ? std::string("ENRV\x07", 5) : std::string("ENRV\x08", 5);
            std::vector<uint8_t> layer_aad(magic.begin(), magic.end());
            layer_aad.insert(layer_aad.end(), layer_nonce.begin(), layer_nonce.end());

            auto enc = AEADEncryptRaw(current, layer_key, layer_nonce, cipher, layer_aad);

            std::vector<uint8_t> next;
            next.insert(next.end(), magic.begin(), magic.end());
            next.insert(next.end(), layer_nonce.begin(), layer_nonce.end());
            next.insert(next.end(), enc.first.begin(), enc.first.end());
            next.insert(next.end(), enc.second.begin(), enc.second.end());
            current.swap(next);
        }

        std::vector<uint8_t> out;
        std::string outer_magic = std::string("ENRV\x06", 5);
        out.insert(out.end(), outer_magic.begin(), outer_magic.end());
        WriteUint32(out, mem_cost);
        WriteUint32(out, iter);
        WriteUint32(out, lanes);
        out.insert(out.end(), salt.begin(), salt.end());
        WriteUint32(out, (uint32_t)N);
        out.insert(out.end(), current.begin(), current.end());
        return out;
    }

    std::vector<uint8_t> OnionDecrypt(const std::vector<uint8_t>& encrypted,
                                      const std::vector<SecureString>& passwords) {
        if (encrypted.size() < 5 + 12 + 16 + 4 + 5 + 12 + 16)
            throw std::runtime_error("Onion payload truncated.");
        if (std::string((const char*)encrypted.data(), 5) != std::string("ENRV\x06", 5))
            throw std::runtime_error("Not an onion container.");

        size_t off = 5;
        uint32_t mem_cost = ReadUint32(&encrypted[off]); off += 4;
        uint32_t iter = ReadUint32(&encrypted[off]); off += 4;
        uint32_t lanes = ReadUint32(&encrypted[off]); off += 4;
        ValidateKdfParameters(mem_cost, iter, lanes);
        std::vector<uint8_t> salt(encrypted.begin() + off, encrypted.begin() + off + 16); off += 16;
        uint32_t N = ReadUint32(&encrypted[off]); off += 4;

        if (N != passwords.size()) throw std::runtime_error("Passphrase count does not match onion layer count.");
        if (N < 2 || N > 20) throw std::runtime_error("Invalid onion layer count.");

        SecureString combined;
        AppendUint32(combined, N);
        for (uint32_t i = 0; i < N; i++) {
            AppendUint32(combined, (uint32_t)passwords[i].size());
            combined.append(passwords[i]);
        }
        SecureBytes master_key;
        if (!DeriveKey(combined, salt, mem_cost, iter, lanes, master_key)) {
            throw std::runtime_error("Onion master key derivation failed.");
        }

        std::vector<uint8_t> current(encrypted.begin() + off, encrypted.end());
        for (int i = (int)N; i >= 1; i--) {
            if (current.size() < 5 + 12 + 16) throw std::runtime_error("Onion layer truncated.");
            std::string magic((const char*)current.data(), 5);
            CipherType cipher;
            if (magic == std::string("ENRV\x07", 5)) cipher = CIPHER_AES_256_GCM;
            else if (magic == std::string("ENRV\x08", 5)) cipher = CIPHER_CHACHA20_POLY1305;
            else throw std::runtime_error("Invalid onion layer magic.");

            std::vector<uint8_t> nonce(current.begin() + 5, current.begin() + 17);
            std::vector<uint8_t> tag(current.end() - 16, current.end());
            std::vector<uint8_t> ct(current.begin() + 17, current.end() - 16);
            std::vector<uint8_t> aad(magic.begin(), magic.end());
            aad.insert(aad.end(), nonce.begin(), nonce.end());

            std::string info = "ENERVO_ONION_v2_LAYER_" + std::to_string(i) + "_OF_" + std::to_string(N);
            SecureBytes layer_key = HKDF_SHA256(master_key, salt, info, 32);
            std::vector<uint8_t> pt = AEADDecryptRaw(ct, tag, layer_key, nonce, cipher, aad);
            current.swap(pt);
        }
        return current;
    }

    // ---------- STEGANOGRAPHY (Non-Overlapping Monotonic Pipeline + Argon2id + Nonce) ----------
    void ImageStegoEncode(const std::string& carrierPath, const std::string& outPath,
                          const std::vector<uint8_t>& enc_payload) {
        QImage img(QString::fromStdString(carrierPath));
        if (img.isNull()) throw std::runtime_error("Cannot load carrier image.");
        img = img.convertToFormat(QImage::Format_ARGB32);

        uint8_t* pixels = img.bits();
        size_t total_bytes = (size_t)img.sizeInBytes();
        if (total_bytes < (16 + 20) * 8 * 5 + 200)
            throw std::runtime_error("Carrier image is too small to embed data.");

        std::vector<uint8_t> stego_salt(16);
        std::vector<uint8_t> stego_nonce(16);
        if (RAND_bytes(stego_salt.data(), 16) != 1 || RAND_bytes(stego_nonce.data(), 16) != 1)
            throw std::runtime_error("CSPRNG failure: cannot generate stego salt/nonce.");

        uint32_t payloadSize = (uint32_t)enc_payload.size();
        if (payloadSize == 0) throw std::runtime_error("Cannot embed empty payload.");

        // Stage 1: Embed 16-byte salt monotonically from idx = 0
        size_t idx = 0;
        {
            std::mt19937 salt_prng(0x5EEDF00Du);
            for (uint8_t b : stego_salt) {
                for (int bit = 0; bit < 8; ++bit) {
                    idx += (salt_prng() % 5) + 1;
                    if (idx >= total_bytes) throw std::runtime_error("Stego salt out of bounds.");
                    pixels[idx] = (pixels[idx] & 0xFE) | ((b >> bit) & 1);
                }
            }
        }

        // Derive Argon2id master key from passphrase + per-carrier salt
        SecureBytes stego_master;
        if (!DeriveKey(master_passphrase, stego_salt, 65536, 3, 4, stego_master))
            throw std::runtime_error("Stego master key derivation failed.");

        // Stage 2: Embed 20-byte header (16-byte nonce + 4-byte length) continuing from idx
        SecureBytes header_key = HKDF_SHA256(stego_master, stego_salt, "ENERVO_STEGO_HEADER_v3", 32);
        std::mt19937 hdr_prng = MakeSeededPrng(header_key.data());

        std::vector<uint8_t> header_buf = stego_nonce;
        WriteUint32(header_buf, payloadSize);
        for (uint8_t b : header_buf) {
            for (int bit = 0; bit < 8; ++bit) {
                idx += (hdr_prng() % 5) + 1;
                if (idx >= total_bytes) throw std::runtime_error("Stego header out of bounds.");
                pixels[idx] = (pixels[idx] & 0xFE) | ((b >> bit) & 1);
            }
        }

        // Stage 3: Embed encrypted payload continuing from idx, keyed with salt + nonce
        std::vector<uint8_t> salt_and_nonce = stego_salt;
        salt_and_nonce.insert(salt_and_nonce.end(), stego_nonce.begin(), stego_nonce.end());
        SecureBytes payload_key = HKDF_SHA256(stego_master, salt_and_nonce, "ENERVO_STEGO_PAYLOAD_v3", 32);
        std::mt19937 payload_prng = MakeSeededPrng(payload_key.data());

        size_t remaining_bytes = (total_bytes > idx + 100) ? (total_bytes - idx - 100) : 0;
        size_t payload_bits = (size_t)payloadSize * 8;
        if (remaining_bytes < payload_bits)
            throw std::runtime_error("Carrier image capacity exceeded for this payload.");
        size_t max_step = std::min<size_t>(32, std::max<size_t>(1, remaining_bytes / payload_bits));

        for (uint8_t byte : enc_payload) {
            for (int bit = 0; bit < 8; ++bit) {
                idx += (payload_prng() % max_step) + 1;
                if (idx >= total_bytes) throw std::runtime_error("Stego payload out of bounds.");
                pixels[idx] = (pixels[idx] & 0xFE) | ((byte >> bit) & 1);
            }
        }

        if (!img.save(QString::fromStdString(outPath), "PNG"))
            throw std::runtime_error("Failed to save steganographic PNG.");
    }

    std::vector<uint8_t> ImageStegoDecode(const std::string& carrierPath) {
        QImage img(QString::fromStdString(carrierPath));
        if (img.isNull()) throw std::runtime_error("Cannot load stego image.");
        img = img.convertToFormat(QImage::Format_ARGB32);

        const uint8_t* pixels = img.bits();
        size_t total_bytes = (size_t)img.sizeInBytes();
        if (total_bytes < (16 + 20) * 8 * 5 + 200)
            throw std::runtime_error("Invalid or undersized stego carrier image.");

        // Stage 1: Extract 16-byte salt monotonically from idx = 0
        size_t idx = 0;
        std::vector<uint8_t> stego_salt(16, 0);
        {
            std::mt19937 salt_prng(0x5EEDF00Du);
            for (size_t i = 0; i < 16; i++) {
                for (int bit = 0; bit < 8; ++bit) {
                    idx += (salt_prng() % 5) + 1;
                    if (idx >= total_bytes) throw std::runtime_error("Stego salt read out of bounds.");
                    stego_salt[i] |= (uint8_t)((pixels[idx] & 1) << bit);
                }
            }
        }

        SecureBytes stego_master;
        if (!DeriveKey(master_passphrase, stego_salt, 65536, 3, 4, stego_master))
            throw std::runtime_error("Stego master key derivation failed.");

        // Stage 2: Extract 20-byte header continuing from idx
        SecureBytes header_key = HKDF_SHA256(stego_master, stego_salt, "ENERVO_STEGO_HEADER_v3", 32);
        std::mt19937 hdr_prng = MakeSeededPrng(header_key.data());

        std::vector<uint8_t> header_buf(20, 0);
        for (size_t i = 0; i < 20; i++) {
            for (int bit = 0; bit < 8; ++bit) {
                idx += (hdr_prng() % 5) + 1;
                if (idx >= total_bytes) throw std::runtime_error("Stego header read out of bounds.");
                header_buf[i] |= (uint8_t)((pixels[idx] & 1) << bit);
            }
        }

        std::vector<uint8_t> stego_nonce(header_buf.begin(), header_buf.begin() + 16);
        uint32_t payloadSize = ReadUint32(&header_buf[16]);
        if (payloadSize == 0 || payloadSize > 50 * 1024 * 1024)
            throw std::runtime_error("Invalid payload size (wrong passphrase or corrupted carrier).");

        // Stage 3: Extract payload continuing from idx, keyed with salt + nonce
        std::vector<uint8_t> salt_and_nonce = stego_salt;
        salt_and_nonce.insert(salt_and_nonce.end(), stego_nonce.begin(), stego_nonce.end());
        SecureBytes payload_key = HKDF_SHA256(stego_master, salt_and_nonce, "ENERVO_STEGO_PAYLOAD_v3", 32);
        std::mt19937 payload_prng = MakeSeededPrng(payload_key.data());

        size_t remaining_bytes = (total_bytes > idx + 100) ? (total_bytes - idx - 100) : 0;
        size_t payload_bits = (size_t)payloadSize * 8;
        if (remaining_bytes < payload_bits)
            throw std::runtime_error("Header claims payload larger than carrier capacity.");
        size_t max_step = std::min<size_t>(32, std::max<size_t>(1, remaining_bytes / payload_bits));

        std::vector<uint8_t> enc_payload(payloadSize, 0);
        for (size_t i = 0; i < payloadSize; ++i) {
            for (int bit = 0; bit < 8; ++bit) {
                idx += (payload_prng() % max_step) + 1;
                if (idx >= total_bytes) throw std::runtime_error("Stego payload read out of bounds.");
                enc_payload[i] |= (uint8_t)((pixels[idx] & 1) << bit);
            }
        }

        return enc_payload;
    }
};

// ==========================================
// 5. SECURE LINE EDIT (UTF-16 Index-Accurate)
// ==========================================
class SecureLineEdit : public QLineEdit {
    Q_OBJECT
private:
    SecureU16Vec secureUnits;
    bool revealed = false;

    void syncDisplay(int newCursorPos = -1) {
        int oldCursor = cursorPosition();
        if (revealed) {
            QString plain;
            plain.reserve((int)secureUnits.size());
            for (char16_t u : secureUnits) plain.append(QChar(u));
            QLineEdit::setText(plain);
            plain.fill(QChar(0));
        } else {
            QString mask;
            mask.fill(QChar(0x2022), (int)secureUnits.size());
            QLineEdit::setText(mask);
        }
        int target = (newCursorPos >= 0) ? newCursorPos : oldCursor;
        setCursorPosition(std::min(std::max(0, target), (int)secureUnits.size()));
    }

    int eraseSelectionIfAny() {
        int pos = cursorPosition();
        if (hasSelectedText()) {
            int s = selectionStart();
            int l = selectedText().length();
            if (s >= 0 && l > 0 && (size_t)(s + l) <= secureUnits.size()) {
                secureUnits.erase(secureUnits.begin() + s, secureUnits.begin() + s + l);
            }
            return s;
        }
        return pos;
    }

public:
    SecureLineEdit(QWidget* parent = nullptr) : QLineEdit(parent) {
        // QLineEdit has no setUndoRedoEnabled; undo/redo is blocked in keyPressEvent
        setInputMethodHints(Qt::ImhHiddenText | Qt::ImhNoPredictiveText |
                            Qt::ImhSensitiveData | Qt::ImhNoAutoUppercase);
        setClearButtonEnabled(false);
        setContextMenuPolicy(Qt::NoContextMenu);
        setDragEnabled(false);
        setAcceptDrops(false);
    }

    ~SecureLineEdit() {
        clearSecureText();
    }

    SecureString takeSecureText() {
        SecureString out = Utf16ToSecureUtf8(secureUnits);
        clearSecureText();
        return out;
    }

    void clearSecureText() {
        if (!secureUnits.empty()) {
            SecureScrubMemory(secureUnits.data(), secureUnits.size() * sizeof(char16_t));
            secureUnits.clear();
        }
        QLineEdit::clear();
        revealed = false;
    }

    void setSecureAscii(const char* data, size_t len) {
        clearSecureText();
        secureUnits.reserve(len);
        for (size_t i = 0; i < len; ++i) secureUnits.push_back(static_cast<unsigned char>(data[i]));
        syncDisplay((int)len);
    }

    void setRevealed(bool r) {
        revealed = r;
        syncDisplay();
    }

    bool isEmpty() const { return secureUnits.empty(); }

protected:
    void keyPressEvent(QKeyEvent* e) override {
        if (e->matches(QKeySequence::Paste)) {
            QString clip = QApplication::clipboard()->text();
            if (!clip.isEmpty()) {
                int basePos = eraseSelectionIfAny();
                if (basePos >= 0 && (size_t)basePos <= secureUnits.size()) {
                    SecureU16Vec ins;
                    ins.reserve((size_t)clip.size());
                    for (QChar ch : clip) {
                        if (ch.isPrint()) ins.push_back(ch.unicode());
                    }
                    secureUnits.insert(secureUnits.begin() + basePos, ins.begin(), ins.end());
                    syncDisplay(basePos + (int)ins.size());
                }
                clip.fill(QChar(0));
            }
            return;
        }
        if (e->matches(QKeySequence::Copy) || e->matches(QKeySequence::Cut)) return;
        if (e->matches(QKeySequence::Undo) || e->matches(QKeySequence::Redo)) return;

        if (e->key() == Qt::Key_Backspace) {
            if (hasSelectedText()) {
                int s = eraseSelectionIfAny();
                syncDisplay(s);
            } else {
                int pos = cursorPosition();
                if (pos > 0 && (size_t)pos <= secureUnits.size()) {
                    int delPos = pos - 1;
                    if (delPos > 0 && QChar::isLowSurrogate(secureUnits[(size_t)delPos]) &&
                        QChar::isHighSurrogate(secureUnits[(size_t)(delPos - 1)])) {
                        delPos--;
                    }
                    secureUnits.erase(secureUnits.begin() + delPos, secureUnits.begin() + pos);
                    syncDisplay(delPos);
                }
            }
            return;
        }

        if (e->key() == Qt::Key_Delete) {
            if (hasSelectedText()) {
                int s = eraseSelectionIfAny();
                syncDisplay(s);
            } else {
                int pos = cursorPosition();
                if (pos >= 0 && (size_t)pos < secureUnits.size()) {
                    int delEnd = pos + 1;
                    if ((size_t)delEnd < secureUnits.size() &&
                        QChar::isHighSurrogate(secureUnits[(size_t)pos]) &&
                        QChar::isLowSurrogate(secureUnits[(size_t)delEnd])) {
                        delEnd++;
                    }
                    secureUnits.erase(secureUnits.begin() + pos, secureUnits.begin() + delEnd);
                    syncDisplay(pos);
                }
            }
            return;
        }

        QString text = e->text();
        if (!text.isEmpty() && text.at(0).isPrint()) {
            int basePos = eraseSelectionIfAny();
            if (basePos >= 0 && (size_t)basePos <= secureUnits.size()) {
                SecureU16Vec ins;
                ins.reserve((size_t)text.size());
                for (QChar ch : text) ins.push_back(ch.unicode());
                secureUnits.insert(secureUnits.begin() + basePos, ins.begin(), ins.end());
                syncDisplay(basePos + (int)ins.size());
            }
            text.fill(QChar(0));
            return;
        }

        QLineEdit::keyPressEvent(e);
    }
};

// ==========================================
// 6. GUI DIALOGS
// ==========================================
class DropStagingDialog : public QDialog {
    Q_OBJECT
public:
    QStringList finalFiles;

    DropStagingDialog(const QStringList& files, QWidget* parent = nullptr) : QDialog(parent), finalFiles(files) {
        setWindowTitle("Confirm Payload");
        resize(600, 300);
        setStyleSheet(R"(
            QDialog { background-color: #18181b; }
            QLabel { color: #ffffff; font-family: 'Segoe UI', Arial; font-size: 14px; font-weight: bold; }
            QPushButton { border-radius: 6px; padding: 8px; font-weight: bold; color: white; font-family: 'Segoe UI'; }
            QListWidget { background-color: #27272a; border: 1px solid #3f3f46; border-radius: 6px; padding: 10px; outline: none; }
            QListWidget::item { background-color: #3f3f46; border-radius: 6px; margin: 5px; }
        )");

        QVBoxLayout* layout = new QVBoxLayout(this);
        layout->addWidget(new QLabel("Files ready to be processed:"));

        QFileIconProvider iconProvider;
        QListWidget* listWidget = new QListWidget(this);
        listWidget->setViewMode(QListView::IconMode);
        listWidget->setIconSize(QSize(64, 64));
        listWidget->setSpacing(10);
        listWidget->setMovement(QListView::Static);
        listWidget->setResizeMode(QListView::Adjust);
        listWidget->setFixedHeight(160);

        for (const QString& f : finalFiles) {
            QFileInfo info(f);
            QListWidgetItem* item = new QListWidgetItem();
            item->setSizeHint(QSize(120, 120));
            listWidget->addItem(item);

            QWidget* widget = new QWidget();
            QVBoxLayout* vBox = new QVBoxLayout(widget);
            vBox->setContentsMargins(5, 5, 5, 5);
            vBox->setSpacing(2);

            QHBoxLayout* hBox = new QHBoxLayout();
            hBox->setContentsMargins(0, 0, 0, 0);
            hBox->addStretch();
            QPushButton* btnClose = new QPushButton("✖");
            btnClose->setFixedSize(22, 22);
            btnClose->setStyleSheet("QPushButton { background-color: transparent; color: #ef4444; border-radius: 11px; font-size: 14px; font-weight: bold; padding: 0px; } QPushButton:hover { background-color: #ef4444; color: white; }");
            hBox->addWidget(btnClose);

            QLabel* iconLabel = new QLabel();
            iconLabel->setPixmap(iconProvider.icon(info).pixmap(48, 48));
            iconLabel->setAlignment(Qt::AlignCenter);

            QLabel* textLabel = new QLabel();
            textLabel->setAlignment(Qt::AlignCenter);
            textLabel->setStyleSheet("font-size: 11px; color: #d4d4d8; font-weight: normal;");
            QFontMetrics metrics(textLabel->font());
            textLabel->setText(metrics.elidedText(info.fileName(), Qt::ElideMiddle, 100));
            textLabel->setToolTip(info.fileName());

            vBox->addLayout(hBox);
            vBox->addWidget(iconLabel);
            vBox->addWidget(textLabel);
            vBox->addStretch();
            listWidget->setItemWidget(item, widget);

            connect(btnClose, &QPushButton::clicked, [this, listWidget, item, f]() {
                finalFiles.removeAll(f);
                delete listWidget->takeItem(listWidget->row(item));
                if (finalFiles.isEmpty()) reject();
            });
        }

        layout->addWidget(listWidget);

        QHBoxLayout* btnLayout = new QHBoxLayout();
        QPushButton* btnProceed = new QPushButton("PROCEED");
        btnProceed->setStyleSheet("QPushButton { background-color: #0284c7; } QPushButton:hover { background-color: #0369a1; } QPushButton:pressed { background-color: #075985; }");
        QPushButton* btnCancel = new QPushButton("CANCEL");
        btnCancel->setStyleSheet("QPushButton { background-color: #dc2626; } QPushButton:hover { background-color: #b91c1c; } QPushButton:pressed { background-color: #7f1d1d; }");
        btnLayout->addStretch();
        btnLayout->addWidget(btnCancel);
        btnLayout->addWidget(btnProceed);
        layout->addLayout(btnLayout);

        connect(btnProceed, &QPushButton::clicked, this, &QDialog::accept);
        connect(btnCancel, &QPushButton::clicked, this, &QDialog::reject);
    }
};

class StegoDialog : public QDialog {
    Q_OBJECT
private:
    EnervoEngine* engine;
    QLineEdit* carrierInput;
    QLineEdit* payloadInput;
    QPushButton* btnEmbed;
    QPushButton* btnExtract;
    std::atomic<bool> working{false};

    void setBusyUi(bool busy) {
        working.store(busy);
        btnEmbed->setEnabled(!busy);
        btnExtract->setEnabled(!busy);
    }

protected:
    void closeEvent(QCloseEvent* e) override {
        if (working.load()) {
            QMessageBox::warning(this, "Busy", "Please wait for the steganography operation to finish.");
            e->ignore();
            return;
        }
        QDialog::closeEvent(e);
    }

public:
    StegoDialog(EnervoEngine* eng, QWidget* parent = nullptr) : QDialog(parent), engine(eng) {
        setWindowTitle("Covert Steganography");
        resize(500, 300);
        setStyleSheet(R"(
            QDialog { background-color: #18181b; }
            QLabel { color: #ffffff; font-family: 'Segoe UI', Arial; font-size: 13px; }
            QLineEdit { background-color: #27272a; border: 1px solid #3f3f46; border-radius: 6px; padding: 6px; color: white; }
            QPushButton { border-radius: 6px; padding: 8px; font-weight: bold; color: white; font-family: 'Segoe UI'; }
        )");

        QVBoxLayout* layout = new QVBoxLayout(this);
        QLabel* title = new QLabel("PRNG-SCATTER LSB IMAGE STEGANOGRAPHY");
        title->setStyleSheet("font-size: 16px; font-weight: bold; color: #38bdf8;");
        layout->addWidget(title);

        layout->addWidget(new QLabel("Carrier Image (.png, .jpg):"));
        QHBoxLayout* carrierLayout = new QHBoxLayout();
        carrierInput = new QLineEdit();
        QPushButton* btnBrowseCarrier = new QPushButton("BROWSE");
        btnBrowseCarrier->setStyleSheet("QPushButton { background-color: #3f3f46; } QPushButton:hover { background-color: #52525b; }");
        carrierLayout->addWidget(carrierInput);
        carrierLayout->addWidget(btnBrowseCarrier);
        layout->addLayout(carrierLayout);

        layout->addWidget(new QLabel("Payload File (To Embed):"));
        QHBoxLayout* payloadLayout = new QHBoxLayout();
        payloadInput = new QLineEdit();
        QPushButton* btnBrowsePayload = new QPushButton("BROWSE");
        btnBrowsePayload->setStyleSheet("QPushButton { background-color: #3f3f46; } QPushButton:hover { background-color: #52525b; }");
        payloadLayout->addWidget(payloadInput);
        payloadLayout->addWidget(btnBrowsePayload);
        layout->addLayout(payloadLayout);

        connect(btnBrowseCarrier, &QPushButton::clicked, [this]() {
            carrierInput->setText(QFileDialog::getOpenFileName(this, "Select Carrier Image", "", "Images (*.png *.jpg *.jpeg)"));
        });
        connect(btnBrowsePayload, &QPushButton::clicked, [this]() {
            payloadInput->setText(QFileDialog::getOpenFileName(this, "Select Payload File"));
        });

        QHBoxLayout* btnLayout = new QHBoxLayout();
        btnEmbed = new QPushButton("EMBED PAYLOAD");
        btnEmbed->setStyleSheet("QPushButton { background-color: #991b1b; } QPushButton:hover { background-color: #b91c1c; }");
        btnExtract = new QPushButton("EXTRACT PAYLOAD");
        btnExtract->setStyleSheet("QPushButton { background-color: #166534; } QPushButton:hover { background-color: #15803d; }");
        btnLayout->addWidget(btnEmbed);
        btnLayout->addWidget(btnExtract);
        layout->addStretch();
        layout->addLayout(btnLayout);

        connect(btnEmbed, &QPushButton::clicked, this, &StegoDialog::RunEmbed);
        connect(btnExtract, &QPushButton::clicked, this, &StegoDialog::RunExtract);
    }

    void RunEmbed() {
        if (working.load() || carrierInput->text().isEmpty() || payloadInput->text().isEmpty()) return;
        QString outPath = QFileDialog::getSaveFileName(this, "Save Stego PNG As", "", "PNG Image (*.png)");
        if (outPath.isEmpty()) return;

        // Capture GUI strings safely on main thread before spawning worker
        std::string carrier = carrierInput->text().toStdString();
        std::string payload = payloadInput->text().toStdString();
        std::string out     = outPath.toStdString();
        QPointer<StegoDialog> self(this);

        setBusyUi(true);
        engine->TaskStart();
        std::thread([eng = this->engine, self, carrier, payload, out]() {
            QString err;
            try {
                std::ifstream file(payload, std::ios::binary | std::ios::ate);
                if (!file) throw std::runtime_error("Cannot open payload file.");
                std::streamsize size = file.tellg();
                if (size <= 0) throw std::runtime_error("Payload file is empty.");
                file.seekg(0, std::ios::beg);
                std::vector<uint8_t> raw_payload((size_t)size);
                if (!file.read((char*)raw_payload.data(), size))
                    throw std::runtime_error("Failed to read payload file.");

                std::vector<uint8_t> enc = eng->CoreEncryptMemory(raw_payload);
                SecureScrubMemory(raw_payload.data(), raw_payload.size());
                eng->ImageStegoEncode(carrier, out, enc);
            } catch (const std::exception& e) {
                err = QString::fromUtf8(e.what());
            }
            eng->TaskEnd();
            if (self) {
                QMetaObject::invokeMethod(self, [self, err]() {
                    if (!self) return;
                    self->setBusyUi(false);
                    if (err.isEmpty()) QMessageBox::information(self, "Success", "Payload encrypted, embedded, and saved.");
                    else QMessageBox::critical(self, "Error", err);
                }, Qt::QueuedConnection);
            }
        }).detach();
    }

    void RunExtract() {
        if (working.load() || carrierInput->text().isEmpty()) return;
        QString outPath = QFileDialog::getSaveFileName(this, "Save Extracted Payload As");
        if (outPath.isEmpty()) return;

        std::string carrier = carrierInput->text().toStdString();
        std::string out     = outPath.toStdString();
        QPointer<StegoDialog> self(this);

        setBusyUi(true);
        engine->TaskStart();
        std::thread([eng = this->engine, self, carrier, out]() {
            QString err;
            try {
                std::vector<uint8_t> enc = eng->ImageStegoDecode(carrier);
                std::vector<uint8_t> dec = eng->CoreDecryptMemory(enc);
                std::ofstream outfile(out, std::ios::binary);
                if (!outfile) throw std::runtime_error("Cannot write extracted payload file.");
                outfile.write((char*)dec.data(), (std::streamsize)dec.size());
                outfile.flush();
                SecureScrubMemory(dec.data(), dec.size());
                if (!outfile.good()) throw std::runtime_error("Disk write error while saving extracted payload.");
            } catch (const std::exception& e) {
                err = QString::fromUtf8(e.what());
            }
            eng->TaskEnd();
            if (self) {
                QMetaObject::invokeMethod(self, [self, err]() {
                    if (!self) return;
                    self->setBusyUi(false);
                    if (err.isEmpty()) QMessageBox::information(self, "Success", "Payload extracted and decrypted.");
                    else QMessageBox::critical(self, "Error", err);
                }, Qt::QueuedConnection);
            }
        }).detach();
    }
};

class MultiLayerDialog : public QDialog {
    Q_OBJECT
private:
    QSpinBox* layerCountSpin;
    QWidget* passContainer;
    QVBoxLayout* passListLayout;
    std::vector<SecureLineEdit*> passInputs;

public:
    MultiLayerDialog(QWidget* parent = nullptr) : QDialog(parent) {
        setWindowTitle("Cascaded Multi-Cipher Onion Engine");
        resize(580, 600);
        setStyleSheet(R"(
            QDialog { background-color: #18181b; }
            QLabel { color: #ffffff; font-family: 'Segoe UI', Arial; font-size: 13px; }
            QSpinBox { background-color: #27272a; color: white; border: 1px solid #3f3f46; border-radius: 6px; padding: 5px; font-weight: bold; }
            QLineEdit { background-color: #27272a; border: 1px solid #3f3f46; border-radius: 6px; padding: 6px; color: white; font-family: Consolas; }
            QPushButton { border-radius: 6px; padding: 8px; font-weight: bold; color: white; font-family: 'Segoe UI'; }
        )");

        QVBoxLayout* layout = new QVBoxLayout(this);
        layout->setSpacing(12);
        QLabel* title = new QLabel("MULTI-CIPHER ONION ENCRYPTION");
        title->setStyleSheet("font-size: 16px; font-weight: bold; color: #38bdf8;");
        layout->addWidget(title);

        QLabel* desc = new QLabel(
            "All layer passphrases are length-prefixed and combined into one Argon2id master key; "
            "per-layer subkeys are derived via HKDF. Breaking fewer than ALL passphrases is infeasible.");
        desc->setWordWrap(true);
        desc->setStyleSheet("color: #a1a1aa; font-size: 12px;");
        layout->addWidget(desc);

        QHBoxLayout* countLayout = new QHBoxLayout();
        countLayout->addWidget(new QLabel("Select Number of Layers (2 to 20):"));
        QPushButton* btnDecLayers = new QPushButton("-");
        btnDecLayers->setFixedSize(36, 32);
        btnDecLayers->setStyleSheet("QPushButton { background-color: #3f3f46; color: white; font-size: 16px; padding: 0px; } QPushButton:hover { background-color: #52525b; } QPushButton:pressed { background-color: #27272a; }");
        layerCountSpin = new QSpinBox();
        layerCountSpin->setRange(2, 20);
        layerCountSpin->setValue(3);
        layerCountSpin->setAlignment(Qt::AlignCenter);
        layerCountSpin->setButtonSymbols(QAbstractSpinBox::NoButtons);
        layerCountSpin->setFixedWidth(60);
        QPushButton* btnIncLayers = new QPushButton("+");
        btnIncLayers->setFixedSize(36, 32);
        btnIncLayers->setStyleSheet("QPushButton { background-color: #3f3f46; color: white; font-size: 16px; padding: 0px; } QPushButton:hover { background-color: #52525b; } QPushButton:pressed { background-color: #27272a; }");
        connect(btnDecLayers, &QPushButton::clicked, [this]() { layerCountSpin->stepDown(); });
        connect(btnIncLayers, &QPushButton::clicked, [this]() { layerCountSpin->stepUp(); });
        countLayout->addWidget(btnDecLayers);
        countLayout->addWidget(layerCountSpin);
        countLayout->addWidget(btnIncLayers);
        layout->addLayout(countLayout);

        QScrollArea* scroll = new QScrollArea();
        scroll->setWidgetResizable(true);
        scroll->setStyleSheet("QScrollArea { border: 1px solid #3f3f46; background-color: #18181b; }");
        passContainer = new QWidget();
        passListLayout = new QVBoxLayout(passContainer);
        passListLayout->setSpacing(8);
        scroll->setWidget(passContainer);
        layout->addWidget(scroll);

        connect(layerCountSpin, QOverload<int>::of(&QSpinBox::valueChanged), this, &MultiLayerDialog::RebuildPasswordFields);
        RebuildPasswordFields(3);

        QHBoxLayout* btnLayout = new QHBoxLayout();
        QPushButton* btnActionEncrypt = new QPushButton("ENCRYPT ONION");
        btnActionEncrypt->setStyleSheet("QPushButton { background-color: #b45309; } QPushButton:hover { background-color: #d97706; } QPushButton:pressed { background-color: #78350f; }");
        QPushButton* btnActionDecrypt = new QPushButton("DECRYPT ONION");
        btnActionDecrypt->setStyleSheet("QPushButton { background-color: #166534; } QPushButton:hover { background-color: #15803d; } QPushButton:pressed { background-color: #14532d; }");
        btnLayout->addWidget(btnActionEncrypt);
        btnLayout->addWidget(btnActionDecrypt);
        layout->addLayout(btnLayout);

        connect(btnActionEncrypt, &QPushButton::clicked, [this]() { done(1); });
        connect(btnActionDecrypt, &QPushButton::clicked, [this]() { done(2); });
    }

    void RebuildPasswordFields(int count) {
        QLayoutItem* item;
        while ((item = passListLayout->takeAt(0)) != nullptr) {
            if (QLayout* childLayout = item->layout()) {
                QLayoutItem* subItem;
                while ((subItem = childLayout->takeAt(0)) != nullptr) {
                    if (QWidget* w = subItem->widget()) delete w;
                    delete subItem;
                }
                delete childLayout;
            } else {
                if (QWidget* w = item->widget()) delete w;
                delete item;
            }
        }
        passInputs.clear();

        for (int i = 0; i < count; i++) {
            QString cipherName = (i % 2 == 0) ? "AES-256-GCM" : "ChaCha20-Poly1305";
            QLabel* lbl = new QLabel(QString("Layer %1 (%2) Passphrase:").arg(i + 1).arg(cipherName));
            lbl->setStyleSheet("color: #38bdf8; font-weight: bold; margin-top: 4px;");

            QHBoxLayout* row = new QHBoxLayout();
            SecureLineEdit* line = new SecureLineEdit();
            line->setPlaceholderText(QString("Enter Secret for Layer %1").arg(i + 1));

            QPushButton* btnGen = new QPushButton("🎲");
            btnGen->setFixedWidth(40);
            btnGen->setStyleSheet("QPushButton { background-color: #3f3f46; color: white; border-radius: 6px; } QPushButton:hover { background-color: #52525b; } QPushButton:pressed { background-color: #27272a; }");

            QPushButton* btnView = new QPushButton("VIEW");
            btnView->setFixedWidth(60);
            btnView->setStyleSheet("QPushButton { background-color: #3f3f46; color: white; border-radius: 6px; font-size: 11px; } QPushButton:hover { background-color: #52525b; } QPushButton:pressed { background-color: #27272a; }");

            connect(btnView, &QPushButton::pressed, [line]() { line->setRevealed(true); });
            connect(btnView, &QPushButton::released, [line]() { line->setRevealed(false); });
            connect(btnGen, &QPushButton::clicked, [line]() {
                const char charset[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789!@#$%^&*()-_=+";
                int charset_len = sizeof(charset) - 1;
                int limit = 256 - (256 % charset_len);
                char buf[25];
                for (int j = 0; j < 24; j++) {
                    uint8_t rand_byte;
                    do {
                        if (RAND_bytes(&rand_byte, 1) != 1) {
                            SecureScrubMemory(buf, sizeof(buf));
                            line->clearSecureText();
                            return;
                        }
                    } while (rand_byte >= limit);
                    buf[j] = charset[rand_byte % charset_len];
                }
                buf[24] = '\0';
                line->setSecureAscii(buf, 24);
                line->setRevealed(true);
                SecureScrubMemory(buf, sizeof(buf));
            });

            row->addWidget(line);
            row->addWidget(btnGen);
            row->addWidget(btnView);
            passListLayout->addWidget(lbl);
            passListLayout->addLayout(row);
            passInputs.push_back(line);
        }
    }

    std::vector<SecureString> GetPassphrases() {
        std::vector<SecureString> out;
        out.reserve(passInputs.size());
        for (auto* input : passInputs) out.push_back(input->takeSecureText());
        return out;
    }
};

class ProgressPopup : public QDialog {
    Q_OBJECT
public:
    QProgressBar* bar;
    QLabel* timeLabel;
    QLabel* fileLabel;
    QPushButton* btnPause;
    QPushButton* btnCancel;
    std::shared_ptr<std::atomic<int>> opState;

    ProgressPopup(const QString& title, std::shared_ptr<std::atomic<int>> state, QWidget* parent = nullptr)
        : QDialog(parent), opState(state) {
        setWindowTitle(title);
        setFixedSize(480, 180);
        setWindowFlags(Qt::Dialog | Qt::CustomizeWindowHint | Qt::WindowTitleHint);
        setWindowModality(Qt::NonModal);

        QVBoxLayout* layout = new QVBoxLayout(this);
        QLabel* lbl = new QLabel("Processing Cryptographic Stream...");
        lbl->setAlignment(Qt::AlignCenter);
        lbl->setStyleSheet("color: #a1a1aa; font-family: 'Segoe UI'; font-size: 13px; margin-bottom: 5px;");
        layout->addWidget(lbl);

        fileLabel = new QLabel("Initializing...");
        fileLabel->setAlignment(Qt::AlignCenter);
        fileLabel->setStyleSheet("color: #38bdf8; font-family: 'Segoe UI'; font-size: 12px; font-weight: bold; margin-bottom: 8px;");
        layout->addWidget(fileLabel);

        bar = new QProgressBar();
        bar->setRange(0, 100);
        bar->setValue(0);
        bar->setTextVisible(true);
        bar->setFormat("%p%");
        bar->setStyleSheet(R"(
            QProgressBar { border: 1px solid #3f3f46; border-radius: 6px; text-align: center; color: white; background-color: #27272a; font-weight: bold; height: 25px; }
            QProgressBar::chunk { background-color: #3b82f6; border-radius: 4px; }
        )");
        layout->addWidget(bar);

        timeLabel = new QLabel("Estimating time remaining...");
        timeLabel->setAlignment(Qt::AlignCenter);
        timeLabel->setStyleSheet("color: #9ca3af; font-family: 'Segoe UI'; font-size: 12px; margin-top: 5px;");
        layout->addWidget(timeLabel);

        QHBoxLayout* btnLayout = new QHBoxLayout();
        btnPause = new QPushButton("PAUSE");
        btnPause->setStyleSheet("QPushButton { background-color: #d97706; color: white; border: none; border-radius: 6px; padding: 6px; font-weight: bold; } QPushButton:hover { background-color: #b45309; } QPushButton:pressed { background-color: #78350f; }");
        btnCancel = new QPushButton("CANCEL");
        btnCancel->setStyleSheet("QPushButton { background-color: #dc2626; color: white; border: none; border-radius: 6px; padding: 6px; font-weight: bold; } QPushButton:hover { background-color: #b91c1c; } QPushButton:pressed { background-color: #7f1d1d; }");
        btnLayout->addWidget(btnPause);
        btnLayout->addWidget(btnCancel);
        layout->addLayout(btnLayout);

        connect(btnPause, &QPushButton::clicked, [this]() {
            if (opState->load() == 0) {
                opState->store(1);
                btnPause->setText("RESUME");
                btnPause->setStyleSheet("QPushButton { background-color: #16a34a; color: white; border: none; border-radius: 6px; padding: 6px; font-weight: bold; } QPushButton:hover { background-color: #15803d; } QPushButton:pressed { background-color: #14532d; }");
                timeLabel->setText("Operation paused.");
            } else if (opState->load() == 1) {
                opState->store(0);
                btnPause->setText("PAUSE");
                btnPause->setStyleSheet("QPushButton { background-color: #d97706; color: white; border: none; border-radius: 6px; padding: 6px; font-weight: bold; } QPushButton:hover { background-color: #b45309; } QPushButton:pressed { background-color: #78350f; }");
            }
        });

        connect(btnCancel, &QPushButton::clicked, [this]() {
            opState->store(2);
            btnCancel->setEnabled(false);
            btnPause->setEnabled(false);
            timeLabel->setText("Cancelling and cleaning up temporary streams...");
        });
    }

    Q_INVOKABLE void updateProgress(int pct, const QString& tStr) {
        bar->setValue(pct);
        if (tStr != "Calculating remaining time...") timeLabel->setText(tStr);
    }

    Q_INVOKABLE void updateFile(const QString& actionText) {
        fileLabel->setText(actionText);
    }
};

class GuideWindow : public QDialog {
public:
    GuideWindow(QWidget* parent = nullptr, bool isWizard = false) : QDialog(parent) {
        setWindowTitle(isWizard ? "Enervo Setup Wizard" : "Enervo User Guide");
        resize(620, 600);
        setStyleSheet(R"(
            QDialog { background-color: #18181b; }
            QLabel { color: #ffffff; font-family: 'Segoe UI', Arial; font-size: 14px; }
            QTextEdit { background-color: #27272a; color: #a1a1aa; border: 1px solid #3f3f46; border-radius: 6px; padding: 10px; font-family: 'Segoe UI', Arial; font-size: 14px; }
            QPushButton { background-color: #3b82f6; color: white; border: none; border-radius: 6px; padding: 10px; font-weight: bold; font-family: 'Segoe UI', Arial; font-size: 14px; }
            QPushButton:hover { background-color: #2563eb; }
            QPushButton:pressed { background-color: #1e3a8a; }
        )");

        QVBoxLayout* layout = new QVBoxLayout(this);
        QLabel* title = new QLabel(isWizard ? "ENERVO SETUP WIZARD" : "ENERVO USER GUIDE");
        title->setStyleSheet("font-size: 20px; font-weight: bold; color: #3b82f6;");
        layout->addWidget(title);

        QTextEdit* text = new QTextEdit();
        text->setReadOnly(true);
        text->setUndoRedoEnabled(false);
        text->setText(
            "1. SYSTEM CLEARANCE\n"
            "Enter a master passphrase (16+ chars, >=90 bits estimated entropy). Auto-locks after 10m.\n\n"
            "2. FILE VAULT & ADAPTIVE COMPRESSION\n"
            "Lock/Unlock files or folders. Adaptive Compression pre-compresses text/code while "
            "bypassing already-compressed media (MKV, MP4, MP3, JPG, ZIP).\n\n"
            "VERSION 25.1 - AUDITED HARDENING\n"
            "- RAII OpenSSL contexts eliminate manual free/double-free risk.\n"
            "- Salted Argon2id + HKDF signed manifests (V3) with constant-time verification.\n"
            "- Non-overlapping monotonic steganography pipeline with 256-bit PRNG seeding.\n"
            "- Two-pass authenticated file decryption (AEAD tag verified before writing plaintext).\n"
            "- UTF-16 index-accurate SecureLineEdit with scrubbed SecureString validation.\n"
            "- Read/write I/O verification prevents data loss before Best-Effort Overwrite.\n"
            "- 'Best-Effort Overwrite': SSD wear leveling / journaling FS may retain blocks;\n"
            "  use full-disk encryption (BitLocker / LUKS / FileVault) for reliable deletion."
        );
        layout->addWidget(text);

        QLabel* devCredit = new QLabel("Created and developed by Manas Verma");
        devCredit->setStyleSheet("font-size: 12px; font-style: italic; color: #71717a;");
        devCredit->setAlignment(Qt::AlignCenter);
        layout->addWidget(devCredit);

        QPushButton* btnOk = new QPushButton(isWizard ? "FINISH SETUP" : "CLOSE GUIDE");
        connect(btnOk, &QPushButton::clicked, this, &QDialog::accept);
        layout->addWidget(btnOk);
    }
};

class CodeEditor : public QTextEdit {
    int currentZoom = 14;
    void applyZoom() {
        this->setStyleSheet(QString(
            "QTextEdit { background-color: #000000; border: 1px solid #3f3f46; border-radius: 6px; padding: 0.4em; font-size: %1px; }"
        ).arg(currentZoom));
    }
public:
    CodeEditor(QWidget* parent = nullptr) : QTextEdit(parent) {
        this->setUndoRedoEnabled(false);
        applyZoom();
    }
protected:
    void wheelEvent(QWheelEvent *e) override {
        if (e->modifiers() & Qt::ControlModifier) {
            if (e->angleDelta().y() > 0) currentZoom += 2;
            else currentZoom = std::max(6, currentZoom - 2);
            applyZoom();
            e->accept();
        } else {
            QTextEdit::wheelEvent(e);
        }
    }
    void keyPressEvent(QKeyEvent *e) override {
        if (e->modifiers() & Qt::ControlModifier) {
            if (e->key() == Qt::Key_Plus || e->key() == Qt::Key_Equal) { currentZoom += 2; applyZoom(); e->accept(); return; }
            else if (e->key() == Qt::Key_Minus) { currentZoom = std::max(6, currentZoom - 2); applyZoom(); e->accept(); return; }
        }
        QTextEdit::keyPressEvent(e);
    }
};

// ==========================================
// 7. MAIN WINDOW
// ==========================================
class EnervoWindow : public QWidget {
    Q_OBJECT
private:
    EnervoEngine engine;
    SecureLineEdit* passInput;
    QPushButton* btnArm;
    QLabel* statusIndicator;
    QCheckBox* checkShred;
    QCheckBox* checkCompress;
    CodeEditor* inputText;
    CodeEditor* outputText;
    QCheckBox* checkBurn;
    QTimer* sessionTimer;
    QWidget* dragOverlay;

    void PrintToTerminal(const QString& msg, const QString& hexColor = "#22c55e") {
        QString html = QString("<span style='color:%1; font-family: Consolas, monospace;'>%2</span>")
                           .arg(hexColor, msg.toHtmlEscaped());
        QMetaObject::invokeMethod(this, "appendTerminalHtml", Qt::QueuedConnection, Q_ARG(QString, html));
    }

    void ApplyButtonStyle(QPushButton* btn, const QString& base, const QString& hover, const QString& press) {
        btn->setStyleSheet(QString(
            "QPushButton { background-color: %1; border: none; border-radius: 6px; padding: 0.4em 0.8em; font-weight: bold; color: white; }"
            "QPushButton:hover { background-color: %2; }"
            "QPushButton:pressed { background-color: %3; }"
        ).arg(base, hover, press));
    }

    void UpdateStyleSheet() {
        this->setStyleSheet(R"(
            QWidget { background-color: #18181b; color: #ffffff; font-family: 'Segoe UI', Arial; font-size: 14px; }
            QLineEdit { background-color: #27272a; border: 1px solid #3f3f46; border-radius: 6px; padding: 0.4em; }
            QCheckBox { spacing: 8px; color: #f59e0b; }
            QCheckBox::indicator { width: 1.5em; height: 1.5em; background-color: #27272a; border: 1px solid #3f3f46; border-radius: 4px; }
            QCheckBox::indicator:checked { background-color: #22c55e; border: 1px solid #16a34a; }
            QLabel { color: #a1a1aa; }
        )");
    }

    bool PreflightCheckETA(size_t total_bytes) {
        double est_speed = 250.0 * 1024 * 1024;
        double est_seconds = (double)total_bytes / est_speed;
        if (est_seconds > 20.0) {
            QString timeStr;
            if (est_seconds < 60) timeStr = QString("About %1 seconds").arg((int)est_seconds);
            else if (est_seconds < 3600) timeStr = QString("About %1 min %2 sec").arg((int)est_seconds / 60).arg((int)est_seconds % 60);
            else timeStr = QString("About %1 hr %2 min").arg((int)est_seconds / 3600).arg(((int)est_seconds % 3600) / 60);
            return QMessageBox::question(this, "Heavy Stream Warning",
                QString("Estimated time for payload: %1.\nProceed?").arg(timeStr),
                QMessageBox::Yes | QMessageBox::No) == QMessageBox::Yes;
        }
        return true;
    }

    std::string GetFileHash(const std::string& path) {
        std::ifstream file(path, std::ios::binary);
        if (!file) return "";
        EvpMdCtxPtr ctx(EVP_MD_CTX_new());
        if (!ctx) return "";
        EVP_DigestInit_ex(ctx.get(), EVP_sha256(), NULL);
        char buf[65536];
        while (file.read(buf, sizeof(buf)) || file.gcount() > 0)
            EVP_DigestUpdate(ctx.get(), buf, (size_t)file.gcount());
        if (file.bad()) return "";
        unsigned char hash[EVP_MAX_MD_SIZE];
        unsigned int len = 0;
        EVP_DigestFinal_ex(ctx.get(), hash, &len);
        std::vector<uint8_t> digest(hash, hash + len);
        return HexEncode(digest);
    }

    static std::vector<uint8_t> HmacBytes(const SecureBytes& key, const std::vector<uint8_t>& data) {
        std::vector<uint8_t> out(32);
        unsigned int len = 32;
        if (!HMAC(EVP_sha256(), key.data(), (int)key.size(), data.data(), data.size(), out.data(), &len))
            throw std::runtime_error("HMAC failed.");
        return out;
    }

public:
    Q_INVOKABLE void appendTerminalHtml(const QString& html) {
        outputText->append(html);
    }

protected:
    void closeEvent(QCloseEvent* e) override {
        if (engine.IsBusy()) {
            QMessageBox::warning(this, "Vault Busy",
                "A cryptographic task is still running. Cancel it or wait for it to finish before exiting.");
            e->ignore();
            return;
        }
        engine.DisarmSystem();
        QWidget::closeEvent(e);
    }

    void resizeEvent(QResizeEvent* e) override {
        QWidget::resizeEvent(e);
        if (dragOverlay) dragOverlay->setGeometry(0, 0, width(), height());
    }

    void dragEnterEvent(QDragEnterEvent *e) override {
        if (e->mimeData()->hasUrls()) {
            e->acceptProposedAction();
            if (dragOverlay) { dragOverlay->raise(); dragOverlay->show(); }
        }
    }

    void dragMoveEvent(QDragMoveEvent *e) override {
        if (e->mimeData()->hasUrls()) e->acceptProposedAction();
        else e->ignore();
    }

    void dragLeaveEvent(QDragLeaveEvent *e) override {
        if (dragOverlay) dragOverlay->hide();
        e->accept();
    }

    void dropEvent(QDropEvent *e) override {
        if (!e->mimeData()->hasUrls()) {
            e->ignore();
            if (dragOverlay) dragOverlay->hide();
            return;
        }
        e->acceptProposedAction();
        if (dragOverlay) dragOverlay->hide();

        if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "Clearance needed. Master vault not armed."); return; }
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }

        QList<QUrl> urls = e->mimeData()->urls();
        QTimer::singleShot(50, this, [this, urls]() {
            if (engine.IsBusy()) return;
            engine.TaskStart();
            std::thread([this, urls]() {
                QStringList plainFiles, encFiles;
                for (const QUrl &url : urls) {
                    QString path = url.toLocalFile();
                    if (path.isEmpty()) continue;
                    QFileInfo info(path);
                    if (info.isDir()) {
                        std::error_code ec;
                        for (const auto& entry : fs::recursive_directory_iterator(
                                 path.toStdString(), fs::directory_options::skip_permission_denied, ec)) {
                            if (ec) { ec.clear(); continue; }
                            if (entry.is_regular_file(ec)) {
                                QString subPath = QString::fromStdString(entry.path().string());
                                if (subPath.endsWith(".enc", Qt::CaseInsensitive)) encFiles.append(subPath);
                                else plainFiles.append(subPath);
                            }
                        }
                    } else if (info.isFile()) {
                        if (path.endsWith(".enc", Qt::CaseInsensitive)) encFiles.append(path);
                        else plainFiles.append(path);
                    }
                }
                engine.TaskEnd();
                QMetaObject::invokeMethod(this, [this, plainFiles, encFiles]() {
                    if (plainFiles.isEmpty() && encFiles.isEmpty()) return;
                    DropStagingDialog dlg(plainFiles + encFiles, this);
                    if (dlg.exec() == QDialog::Accepted) {
                        QStringList finalPlain, finalEnc;
                        for (const QString& f : dlg.finalFiles) {
                            if (f.endsWith(".enc", Qt::CaseInsensitive)) finalEnc.append(f);
                            else finalPlain.append(f);
                        }
                        if (!finalPlain.isEmpty() && !finalEnc.isEmpty()) {
                            QMessageBox::information(this, "Mixed Drop",
                                "Both encrypted (.enc) and unencrypted files were dropped. "
                                "Locking unencrypted files first; drop the .enc files separately to unlock.");
                            ProcessLock(finalPlain);
                        } else if (!finalPlain.isEmpty()) {
                            ProcessLock(finalPlain);
                        } else if (!finalEnc.isEmpty()) {
                            ProcessUnlock(finalEnc);
                        }
                    }
                }, Qt::QueuedConnection);
            }).detach();
        });
    }

public:
    EnervoWindow() {
        setWindowTitle("Enervo Encryption");
        resize(1300, 800);
        setAcceptDrops(true);
        UpdateStyleSheet();

        sessionTimer = new QTimer(this);
        connect(sessionTimer, &QTimer::timeout, this, [this]() {
            if (engine.IsBusy() || QApplication::activeModalWidget() != nullptr) { sessionTimer->start(600000); return; }
            if (engine.IsArmed()) {
                engine.DisarmSystem();
                ApplyButtonStyle(btnArm, "#3b82f6", "#2563eb", "#1e3a8a");
                btnArm->setText("ARM SYSTEM");
                statusIndicator->setText("🔴 LOCKED");
                statusIndicator->setStyleSheet("color: #ef4444; font-weight: bold; font-size: 1.1em;");
                PrintToTerminal("[SYSTEM] Session timed out. Vault auto-disarmed.", "#ef4444");
            }
        });

        QHBoxLayout* mainLayout = new QHBoxLayout(this);
        mainLayout->setContentsMargins(15, 15, 15, 15);
        mainLayout->setSpacing(20);

        QWidget* sidebar = new QWidget();
        sidebar->setMinimumWidth(260);
        sidebar->setMaximumWidth(360);
        QVBoxLayout* sideLayout = new QVBoxLayout(sidebar);

        QLabel* title = new QLabel("ENERVO\nENCRYPTION");
        title->setStyleSheet("font-size: 1.8em; font-weight: bold; color: #3b82f6;");
        sideLayout->addWidget(title);
        sideLayout->addWidget(new QLabel("1. SYSTEM CLEARANCE"));

        QHBoxLayout* passLayout = new QHBoxLayout();
        passLayout->setContentsMargins(0, 0, 0, 0);
        passInput = new SecureLineEdit();
        passInput->setPlaceholderText("Enter Master Passphrase");

        QPushButton* btnGenPass = new QPushButton("🎲");
        btnGenPass->setFixedWidth(40);
        btnGenPass->setToolTip("Generate Pure Cryptographic Noise");
        ApplyButtonStyle(btnGenPass, "#3f3f46", "#52525b", "#27272a");
        connect(btnGenPass, &QPushButton::clicked, [this]() { GeneratePassphrase(passInput); });

        QPushButton* btnView = new QPushButton("VIEW");
        btnView->setFixedWidth(80);
        ApplyButtonStyle(btnView, "#3f3f46", "#52525b", "#27272a");
        connect(btnView, &QPushButton::pressed, [this]() { passInput->setRevealed(true); });
        connect(btnView, &QPushButton::released, [this]() { passInput->setRevealed(false); });

        passLayout->addWidget(passInput);
        passLayout->addWidget(btnGenPass);
        passLayout->addWidget(btnView);
        sideLayout->addLayout(passLayout);

        QHBoxLayout* armLayout = new QHBoxLayout();
        armLayout->setContentsMargins(0, 0, 0, 0);
        btnArm = new QPushButton("ARM SYSTEM");
        ApplyButtonStyle(btnArm, "#3b82f6", "#2563eb", "#1e3a8a");
        statusIndicator = new QLabel("🔴 LOCKED");
        statusIndicator->setStyleSheet("color: #ef4444; font-weight: bold; font-size: 1.1em;");
        statusIndicator->setAlignment(Qt::AlignVCenter | Qt::AlignLeft);
        armLayout->addWidget(btnArm);
        armLayout->addWidget(statusIndicator);
        sideLayout->addLayout(armLayout);
        connect(btnArm, &QPushButton::clicked, this, &EnervoWindow::ToggleArm);

        sideLayout->addSpacing(20);
        sideLayout->addWidget(new QLabel("2. FILE VAULT CONFIGURATION"));

        checkCompress = new QCheckBox("Adaptive Pre-Compression (Lossless)");
        checkCompress->setChecked(true);
        checkCompress->setStyleSheet("color: #38bdf8; font-size: 0.9em;");
        sideLayout->addWidget(checkCompress);

        checkShred = new QCheckBox("Best-Effort Overwrite (Not SSD-Safe)");
        checkShred->setToolTip(
            "Three-pass random overwrite before deletion. Modern SSDs with wear leveling, "
            "journaling filesystems, and copy-on-write filesystems may retain original blocks. "
            "For reliable deletion use full-disk encryption (BitLocker, LUKS, FileVault).");
        checkShred->setStyleSheet("color: #ef4444; font-size: 0.9em;");
        sideLayout->addWidget(checkShred);

        QHBoxLayout* lockLayout = new QHBoxLayout();
        QPushButton* btnLockFiles = new QPushButton("[ LOCK FILES ]");
        ApplyButtonStyle(btnLockFiles, "#b45309", "#d97706", "#78350f");
        QPushButton* btnLockFolder = new QPushButton("[ LOCK FOLDER ]");
        ApplyButtonStyle(btnLockFolder, "#b45309", "#d97706", "#78350f");
        lockLayout->addWidget(btnLockFiles);
        lockLayout->addWidget(btnLockFolder);
        sideLayout->addLayout(lockLayout);

        QHBoxLayout* unlockLayout = new QHBoxLayout();
        QPushButton* btnUnlockFiles = new QPushButton("[ UNLOCK FILES ]");
        ApplyButtonStyle(btnUnlockFiles, "#3f3f46", "#52525b", "#27272a");
        QPushButton* btnUnlockFolder = new QPushButton("[ UNLOCK FOLDER ]");
        ApplyButtonStyle(btnUnlockFolder, "#3f3f46", "#52525b", "#27272a");
        unlockLayout->addWidget(btnUnlockFiles);
        unlockLayout->addWidget(btnUnlockFolder);
        sideLayout->addLayout(unlockLayout);

        sideLayout->addSpacing(20);
        sideLayout->addWidget(new QLabel("3. TEXT & ONION PROTOCOLS"));

        checkBurn = new QCheckBox("Burn After Reading");
        sideLayout->addWidget(checkBurn);

        QPushButton* btnOnion = new QPushButton("✨ MULTI-LAYER ONION CIPHER");
        ApplyButtonStyle(btnOnion, "#0284c7", "#0369a1", "#075985");
        sideLayout->addWidget(btnOnion);
        connect(btnOnion, &QPushButton::clicked, this, &EnervoWindow::LaunchMultiLayerModal);

        QPushButton* btnEncText = new QPushButton("ENCRYPT PAYLOAD (SINGLE)");
        ApplyButtonStyle(btnEncText, "#991b1b", "#b91c1c", "#7f1d1d");
        QPushButton* btnDecText = new QPushButton("DECRYPT PAYLOAD (SINGLE)");
        ApplyButtonStyle(btnDecText, "#166534", "#15803d", "#14532d");
        sideLayout->addWidget(btnEncText);
        sideLayout->addWidget(btnDecText);

        sideLayout->addSpacing(20);
        sideLayout->addWidget(new QLabel("4. OPSEC & UTILITIES"));

        QPushButton* btnRamViewer = new QPushButton("RAM-ONLY PREVIEWER");
        ApplyButtonStyle(btnRamViewer, "#0284c7", "#0369a1", "#075985");
        sideLayout->addWidget(btnRamViewer);

        QPushButton* btnStego = new QPushButton("COVERT STEGANOGRAPHY");
        ApplyButtonStyle(btnStego, "#991b1b", "#b91c1c", "#7f1d1d");
        sideLayout->addWidget(btnStego);
        connect(btnStego, &QPushButton::clicked, [this]() {
            if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "Clearance needed. Master vault not armed."); return; }
            if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
            StegoDialog stegoDlg(&engine, this);
            stegoDlg.exec();
        });

        QHBoxLayout* manifestLayout = new QHBoxLayout();
        QPushButton* btnGenManifest = new QPushButton("GEN. MANIFEST");
        ApplyButtonStyle(btnGenManifest, "#4b5563", "#6b7280", "#374151");
        QPushButton* btnVerifyRot = new QPushButton("VERIFY BIT-ROT");
        ApplyButtonStyle(btnVerifyRot, "#4b5563", "#6b7280", "#374151");
        manifestLayout->addWidget(btnGenManifest);
        manifestLayout->addWidget(btnVerifyRot);
        sideLayout->addLayout(manifestLayout);

        sideLayout->addStretch();
        mainLayout->addWidget(sidebar);

        QSplitter* workspace = new QSplitter(Qt::Horizontal, this);

        QWidget* inputCol = new QWidget();
        QVBoxLayout* inputLayout = new QVBoxLayout(inputCol);
        QHBoxLayout* inHeader = new QHBoxLayout();
        inHeader->setContentsMargins(0, 0, 0, 0);
        inHeader->addWidget(new QLabel("INPUT SOURCE"));
        inHeader->addStretch();
        QPushButton* btnClearIn = new QPushButton("CLEAR INPUT");
        ApplyButtonStyle(btnClearIn, "#3f3f46", "#52525b", "#27272a");
        connect(btnClearIn, &QPushButton::clicked, [this]() { inputText->clear(); });
        inHeader->addWidget(btnClearIn);
        inputLayout->addLayout(inHeader);
        inputText = new CodeEditor();
        inputLayout->addWidget(inputText);
        workspace->addWidget(inputCol);

        QWidget* outputCol = new QWidget();
        QVBoxLayout* outputLayout = new QVBoxLayout(outputCol);
        QHBoxLayout* outHeader = new QHBoxLayout();
        outHeader->setContentsMargins(0, 0, 0, 0);
        outHeader->addWidget(new QLabel("SECURE OUTPUT TERMINAL"));
        outHeader->addStretch();

        QPushButton* btnGuide = new QPushButton("USER GUIDE");
        ApplyButtonStyle(btnGuide, "#4b5563", "#6b7280", "#374151");
        connect(btnGuide, &QPushButton::clicked, [this]() { GuideWindow guide(this, false); guide.exec(); });
        outHeader->addWidget(btnGuide);

        QPushButton* btnCopy = new QPushButton("COPY CLIPBOARD");
        ApplyButtonStyle(btnCopy, "#3f3f46", "#52525b", "#27272a");
        connect(btnCopy, &QPushButton::clicked, [this]() {
            QMessageBox::StandardButton r = QMessageBox::warning(this, "Clipboard Exposure",
                "Copying output to the clipboard exposes it to clipboard managers, "
                "cloud sync tools, and other applications.\n\nContinue?",
                QMessageBox::Yes | QMessageBox::No);
            if (r != QMessageBox::Yes) return;
            QApplication::clipboard()->setText(outputText->toPlainText());
            PrintToTerminal("[SYSTEM] Copied to clipboard. Content may persist in OS clipboard history.", "#f59e0b");
        });
        outHeader->addWidget(btnCopy);
        outputLayout->addLayout(outHeader);
        outputText = new CodeEditor();
        outputText->setReadOnly(true);
        outputLayout->addWidget(outputText);
        workspace->addWidget(outputCol);
        mainLayout->addWidget(workspace);

        dragOverlay = new QWidget(this);
        dragOverlay->setAttribute(Qt::WA_TransparentForMouseEvents);
        dragOverlay->setStyleSheet("background-color: rgba(15, 23, 42, 0.85); border: 4px dashed #38bdf8; border-radius: 12px;");
        dragOverlay->hide();
        QVBoxLayout* overlayLayout = new QVBoxLayout(dragOverlay);
        QLabel* overlayIcon = new QLabel("📎");
        overlayIcon->setStyleSheet("font-size: 72px; color: #38bdf8; background: transparent; border: none;");
        overlayIcon->setAlignment(Qt::AlignCenter);
        QLabel* overlayText = new QLabel("Drop files here to process");
        overlayText->setStyleSheet("font-size: 28px; font-weight: bold; color: #38bdf8; background: transparent; border: none;");
        overlayText->setAlignment(Qt::AlignCenter);
        overlayLayout->addStretch();
        overlayLayout->addWidget(overlayIcon);
        overlayLayout->addWidget(overlayText);
        overlayLayout->addStretch();

        connect(btnLockFiles, &QPushButton::clicked, [this]() {
            if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
            if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }
            QStringList files = QFileDialog::getOpenFileNames(this, "Select Files to Lock");
            if (!files.isEmpty()) ProcessLock(files);
        });

        connect(btnLockFolder, &QPushButton::clicked, [this]() {
            if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
            if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }
            QString folder = QFileDialog::getExistingDirectory(this, "Select Folder to Lock");
            if (folder.isEmpty()) return;
            QStringList valid;
            std::error_code ec;
            for (const auto& entry : fs::recursive_directory_iterator(
                     folder.toStdString(), fs::directory_options::skip_permission_denied, ec)) {
                if (ec) { ec.clear(); continue; }
                if (entry.is_regular_file(ec) && entry.path().extension() != ".enc")
                    valid.append(QString::fromStdString(entry.path().string()));
            }
            if (!valid.isEmpty()) ProcessLock(valid);
        });

        connect(btnUnlockFiles, &QPushButton::clicked, [this]() {
            if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
            if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }
            QStringList files = QFileDialog::getOpenFileNames(this, "Select Files to Unlock", "", "Encrypted Files (*.enc)");
            if (!files.isEmpty()) ProcessUnlock(files);
        });

        connect(btnUnlockFolder, &QPushButton::clicked, [this]() {
            if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
            if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }
            QString folder = QFileDialog::getExistingDirectory(this, "Select Folder to Unlock");
            if (folder.isEmpty()) return;
            QStringList valid;
            std::error_code ec;
            for (const auto& entry : fs::recursive_directory_iterator(
                     folder.toStdString(), fs::directory_options::skip_permission_denied, ec)) {
                if (ec) { ec.clear(); continue; }
                if (entry.is_regular_file(ec) && entry.path().extension() == ".enc")
                    valid.append(QString::fromStdString(entry.path().string()));
            }
            if (!valid.isEmpty()) ProcessUnlock(valid);
        });

        connect(btnEncText, &QPushButton::clicked, this, &EnervoWindow::EncryptText);
        connect(btnDecText, &QPushButton::clicked, this, &EnervoWindow::DecryptText);
        connect(btnGenManifest, &QPushButton::clicked, this, &EnervoWindow::GenerateManifest);
        connect(btnVerifyRot, &QPushButton::clicked, this, &EnervoWindow::VerifyManifest);

        connect(btnRamViewer, &QPushButton::clicked, [this]() {
            if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
            if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
            QString file = QFileDialog::getOpenFileName(this, "Select Encrypted File to Preview in RAM", "", "Encrypted Files (*.enc)");
            if (file.isEmpty()) return;

            engine.TaskStart();
            std::thread([this, file]() {
                try {
                    SecureBytes dec_data = engine.DecryptFileToMemory(file.toStdString());
                    QMetaObject::invokeMethod(this, [this, dec_data, file]() {
                        QDialog viewer(this);
                        viewer.setWindowTitle("RAM-Only Preview: " + QFileInfo(file).fileName());
                        viewer.resize(800, 600);
                        QVBoxLayout* layout = new QVBoxLayout(&viewer);
                        viewer.setStyleSheet("QDialog { background-color: #18181b; color: white; }");
                        QPixmap pixmap;
                        if (pixmap.loadFromData(dec_data.data(), (uint)dec_data.size())) {
                            QLabel* lbl = new QLabel();
                            lbl->setPixmap(pixmap.scaled(780, 580, Qt::KeepAspectRatio, Qt::SmoothTransformation));
                            lbl->setAlignment(Qt::AlignCenter);
                            layout->addWidget(lbl);
                        } else {
                            QTextEdit* text = new QTextEdit();
                            text->setReadOnly(true);
                            text->setStyleSheet("background-color: #27272a; border: 1px solid #3f3f46; color: #a1a1aa; font-family: Consolas;");
                            text->setPlainText(QString::fromUtf8((const char*)dec_data.data(), (int)dec_data.size()));
                            layout->addWidget(text);
                        }
                        viewer.exec();
                    }, Qt::BlockingQueuedConnection);
                } catch (const std::exception& ex) {
                    PrintToTerminal(QString("[VIEWER ERROR] %1").arg(ex.what()), "#ef4444");
                }
                engine.TaskEnd();
            }).detach();
        });
    }

private:
    void ToggleArm() {
        if (!engine.IsArmed()) {
            SecureString secPass = passInput->takeSecureText();
            if (secPass.empty()) { QMessageBox::warning(this, "Empty", "Enter a master passphrase."); return; }
            if (IsPassphraseWeak(secPass)) {
                QMessageBox::critical(this, "Weak Passphrase",
                    "Master passphrase must be 16+ chars with >=90 bits estimated entropy, "
                    "no keyboard walks, no long sequences, and no repeated substrings.");
                return;
            }
            engine.ArmSystem(secPass);
            sessionTimer->start(600000);
            ApplyButtonStyle(btnArm, "#b45309", "#d97706", "#78350f");
            btnArm->setText("DISARM VAULT");
            statusIndicator->setText("🟢 ARMED");
            statusIndicator->setStyleSheet("color: #22c55e; font-weight: bold; font-size: 1.1em;");
        } else {
            if (engine.IsBusy()) { QMessageBox::warning(this, "System Busy", "Cannot disarm while background jobs are running."); return; }
            sessionTimer->stop();
            engine.DisarmSystem();
            ApplyButtonStyle(btnArm, "#3b82f6", "#2563eb", "#1e3a8a");
            btnArm->setText("ARM SYSTEM");
            statusIndicator->setText("🔴 LOCKED");
            statusIndicator->setStyleSheet("color: #ef4444; font-weight: bold; font-size: 1.1em;");
        }
    }

    void GeneratePassphrase(SecureLineEdit* targetInput) {
        if (!targetInput) return;
        const char charset[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789!@#$%^&*()-_=+";
        int charset_len = sizeof(charset) - 1;
        int limit = 256 - (256 % charset_len);
        char buf[25];
        for (int i = 0; i < 24; i++) {
            uint8_t rand_byte;
            do {
                if (RAND_bytes(&rand_byte, 1) != 1) {
                    SecureScrubMemory(buf, sizeof(buf));
                    PrintToTerminal("[SYSTEM] CSPRNG unavailable. Passphrase generation aborted.", "#ef4444");
                    return;
                }
            } while (rand_byte >= limit);
            buf[i] = charset[rand_byte % charset_len];
        }
        buf[24] = '\0';
        targetInput->setSecureAscii(buf, 24);
        targetInput->setRevealed(true);
        SecureScrubMemory(buf, sizeof(buf));
        PrintToTerminal("[SYSTEM] Generated cryptographic noise string (24 chars, rejection-sampled).", "#38bdf8");
    }

    void GenerateManifest() {
        if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
        QString folder = QFileDialog::getExistingDirectory(this, "Select Folder to Generate Manifest");
        if (folder.isEmpty()) return;

        engine.TaskStart();
        outputText->clear();
        PrintToTerminal("[SYSTEM] Computing SHA-256 hashes and signing manifest with Argon2id + HMAC...", "#38bdf8");

        std::thread([this, folder]() {
            try {
                int count = 0;
                std::string folder_str = folder.toStdString();
                std::string manifest_path = folder_str + "/enervo_bitrot.manifest";
                std::string content;

                std::error_code ec;
                for (const auto& entry : fs::recursive_directory_iterator(
                         folder_str, fs::directory_options::skip_permission_denied, ec)) {
                    if (ec) { ec.clear(); continue; }
                    if (entry.is_regular_file(ec) && entry.path().filename() != "enervo_bitrot.manifest") {
                        std::string h = GetFileHash(entry.path().string());
                        if (h.empty()) continue;
                        std::string relative = fs::relative(entry.path(), folder_str, ec).string();
                        content += h + " *" + relative + "\n";
                        count++;
                    }
                }

                std::vector<uint8_t> salt(16);
                if (RAND_bytes(salt.data(), 16) != 1) throw std::runtime_error("CSPRNG failure generating manifest salt.");
                SecureBytes key = engine.DeriveManifestKey(salt);
                std::vector<uint8_t> content_bytes(content.begin(), content.end());
                std::vector<uint8_t> sig = HmacBytes(key, content_bytes);

                std::ofstream manifest(manifest_path, std::ios::binary);
                if (!manifest) throw std::runtime_error("Cannot write manifest file.");
                manifest << "ENERVO_MANIFEST_V3\nSALT:" << HexEncode(salt)
                         << "\nSIG:" << HexEncode(sig) << "\n" << content;
                manifest.flush();
                if (!manifest.good()) throw std::runtime_error("Disk write error saving manifest.");
                manifest.close();

                PrintToTerminal(QString("[SUCCESS] Argon2id-signed V3 manifest generated for %1 files.").arg(count));
            } catch (const std::exception& ex) {
                PrintToTerminal(QString("[ERROR] %1").arg(ex.what()), "#ef4444");
            }
            engine.TaskEnd();
        }).detach();
    }

    void VerifyManifest() {
        if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
        QString manifest_file = QFileDialog::getOpenFileName(this, "Select Manifest File", "", "Manifest Files (*.manifest)");
        if (manifest_file.isEmpty()) return;

        engine.TaskStart();
        outputText->clear();
        PrintToTerminal("[SYSTEM] Deriving Argon2id manifest key and verifying HMAC signature...", "#38bdf8");

        std::thread([this, manifest_file]() {
            try {
                std::ifstream file(manifest_file.toStdString(), std::ios::binary);
                if (!file) throw std::runtime_error("Cannot open manifest file.");

                std::string hdr, salt_line, sig_line;
                if (!std::getline(file, hdr) || hdr != "ENERVO_MANIFEST_V3")
                    throw std::runtime_error("Not a signed V3 manifest. Regenerate with GEN. MANIFEST.");
                if (!std::getline(file, salt_line) || salt_line.rfind("SALT:", 0) != 0)
                    throw std::runtime_error("Missing manifest salt header.");
                if (!std::getline(file, sig_line) || sig_line.rfind("SIG:", 0) != 0)
                    throw std::runtime_error("Missing signature line.");

                std::vector<uint8_t> salt, expected_sig;
                if (!HexDecode(salt_line.substr(5), salt) || salt.size() != 16)
                    throw std::runtime_error("Malformed manifest salt.");
                if (!HexDecode(sig_line.substr(4), expected_sig) || expected_sig.size() != 32)
                    throw std::runtime_error("Malformed manifest signature.");

                std::stringstream ss;
                ss << file.rdbuf();
                std::string content = ss.str();

                SecureBytes key = engine.DeriveManifestKey(salt);
                std::vector<uint8_t> content_bytes(content.begin(), content.end());
                std::vector<uint8_t> actual_sig = HmacBytes(key, content_bytes);

                if (actual_sig.size() != 32 || CRYPTO_memcmp(actual_sig.data(), expected_sig.data(), 32) != 0) {
                    PrintToTerminal("[ERROR] Manifest HMAC signature INVALID. Manifest tampered with or wrong passphrase.", "#ef4444");
                    engine.TaskEnd();
                    return;
                }
                PrintToTerminal("[SYSTEM] Manifest signature verified. Now checking file hashes...", "#38bdf8");

                std::string base_dir = fs::path(manifest_file.toStdString()).parent_path().string();
                std::stringstream cs(content);
                std::string line;
                int passed = 0, failed = 0;
                std::set<std::string> listed;

                while (std::getline(cs, line)) {
                    if (line.length() > 66 && line[64] == ' ' && line[65] == '*') {
                        std::string expected_hash = line.substr(0, 64);
                        std::string rel_path = line.substr(66);
                        listed.insert(rel_path);
                        std::string full_path = base_dir + "/" + rel_path;
                        if (fs::exists(full_path)) {
                            if (GetFileHash(full_path) == expected_hash) passed++;
                            else {
                                failed++;
                                PrintToTerminal(QString("[CORRUPT] %1").arg(QString::fromStdString(rel_path)), "#ef4444");
                            }
                        } else {
                            failed++;
                            PrintToTerminal(QString("[MISSING] %1").arg(QString::fromStdString(rel_path)), "#ef4444");
                        }
                    }
                }

                std::error_code ec;
                for (const auto& entry : fs::recursive_directory_iterator(
                         base_dir, fs::directory_options::skip_permission_denied, ec)) {
                    if (ec) { ec.clear(); continue; }
                    if (entry.is_regular_file(ec)) {
                        std::string rel = fs::relative(entry.path(), base_dir, ec).string();
                        if (rel == "enervo_bitrot.manifest") continue;
                        if (!listed.count(rel))
                            PrintToTerminal(QString("[UNLISTED] %1").arg(QString::fromStdString(rel)), "#f59e0b");
                    }
                }

                if (failed == 0) PrintToTerminal(QString("[SUCCESS] %1 files mathematically healthy.").arg(passed));
                else PrintToTerminal(QString("[WARNING] %1 passed, %2 failed.").arg(passed).arg(failed), "#f59e0b");
            } catch (const std::exception& ex) {
                PrintToTerminal(QString("[ERROR] %1").arg(ex.what()), "#ef4444");
            }
            engine.TaskEnd();
        }).detach();
    }

    void LaunchMultiLayerModal() {
        if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
        QString text = inputText->toPlainText().trimmed();
        if (text.isEmpty()) { QMessageBox::warning(this, "Empty Source", "Please input text into the INPUT SOURCE box first."); return; }

        MultiLayerDialog dlg(this);
        int res = dlg.exec();
        if (res == 0) return;

        std::vector<SecureString> passwords = dlg.GetPassphrases();
        for (const auto& p : passwords) {
            if (IsPassphraseWeak(p)) {
                QMessageBox::critical(this, "Security Error",
                    "Every layer passphrase must meet the same strength requirements as the main vault.");
                return;
            }
        }

        outputText->clear();
        engine.TaskStart();

        if (res == 1) {
            std::thread([this, text, passwords = std::move(passwords)]() {
                try {
                    std::string msg = text.toStdString();
                    std::vector<uint8_t> plain(msg.begin(), msg.end());
                    SecureScrubMemory(&msg[0], msg.size());
                    std::vector<uint8_t> encrypted = engine.OnionEncrypt(plain, passwords, 65536, 3, 4);
                    SecureScrubMemory(plain.data(), plain.size());
                    std::string b64 = Base64UrlEncode(encrypted);
                    PrintToTerminal(QString("[SYSTEM] Onion encrypted with %1 layers (HKDF from combined passphrases).").arg((int)passwords.size()), "#38bdf8");
                    PrintToTerminal(QString::fromStdString(b64), "#22c55e");
                } catch (const std::exception& ex) {
                    PrintToTerminal(QString("[FATAL ERROR] %1").arg(ex.what()), "#ef4444");
                }
                engine.TaskEnd();
            }).detach();
        } else if (res == 2) {
            std::thread([this, text, passwords = std::move(passwords)]() {
                try {
                    QString clean = text;
                    clean.remove(QRegularExpression("\\s+"));
                    while (clean.length() % 4 != 0) clean.append('=');
                    std::vector<uint8_t> enc_payload = Base64UrlDecode(clean.toStdString());
                    std::vector<uint8_t> dec = engine.OnionDecrypt(enc_payload, passwords);
                    QString outText = QString::fromUtf8(reinterpret_cast<const char*>(dec.data()), (int)dec.size());
                    SecureScrubMemory(dec.data(), dec.size());
                    PrintToTerminal(QString("[SYSTEM] Onion decrypted (%1 layers peeled).").arg((int)passwords.size()), "#38bdf8");
                    PrintToTerminal(outText, "#22c55e");
                } catch (const std::exception& ex) {
                    PrintToTerminal(QString("[FATAL ERROR] Onion decryption failed: %1").arg(ex.what()), "#ef4444");
                }
                engine.TaskEnd();
            }).detach();
        }

        if (checkBurn->isChecked()) inputText->clear();
    }

    void ProcessLock(QStringList files) {
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }
        bool shred = checkShred->isChecked();
        bool compress = checkCompress->isChecked();
        size_t total_bytes = 0;
        std::vector<std::string> valid_files;

        for (const QString& qf : files) {
            std::string f = qf.toStdString();
            if (qf.endsWith(".enc", Qt::CaseInsensitive)) continue;
            valid_files.push_back(f);
            try { total_bytes += (size_t)fs::file_size(f) * (shred ? 4 : 1); } catch (...) {}
            PrintToTerminal(QString("[SYSTEM] Queued for Encryption: %1").arg(QFileInfo(qf).fileName()));
        }
        if (valid_files.empty()) { PrintToTerminal("[SYSTEM] No valid files were queued.", "#f59e0b"); return; }
        if (!PreflightCheckETA(total_bytes)) return;

        engine.TaskStart();
        auto opState = std::make_shared<std::atomic<int>>(0);
        ProgressPopup* progress = new ProgressPopup("Encrypting Stream", opState, this);
        progress->setStyleSheet(this->styleSheet());
        progress->show();

        std::thread([this, valid_files, shred, compress, total_bytes, progress, opState]() {
            const int total_files = (int)valid_files.size();
            std::atomic<size_t> processed{0};
            std::atomic<int> last_pct{-1};
            int files_done = 0, files_failed = 0;
            auto last_time = std::chrono::steady_clock::now();
            double smoothed_speed = 0.0;
            size_t bytes_at_last_tick = 0;
            std::mutex eta_mtx;

            for (int fi = 0; fi < total_files; ++fi) {
                if (opState->load() == 2) break;
                const std::string& file = valid_files[(size_t)fi];
                QString qFilename = QFileInfo(QString::fromStdString(file)).fileName();

                if (fs::exists(file + ".enc")) {
                    size_t skip_bytes = 0;
                    try { skip_bytes = (size_t)fs::file_size(file) * (shred ? 4 : 1); } catch (...) {}
                    processed.fetch_add(skip_bytes);
                    PrintToTerminal(QString("[SKIP] %1 already has an .enc copy.").arg(qFilename), "#f59e0b");
                    continue;
                }

                QString ext = QFileInfo(QString::fromStdString(file)).suffix().toLower();
                bool should_compress = compress;
                if (should_compress) {
                    static const std::set<QString> incompressible = {
                        "mp4","mkv","avi","mov","webm","mp3","flac","wav",
                        "jpg","jpeg","png","gif","zip","rar","7z","gz","tgz"
                    };
                    if (incompressible.count(ext)) should_compress = false;
                }

                QString label = QString("Encrypting file %1 of %2: %3").arg(fi + 1).arg(total_files).arg(qFilename);
                QMetaObject::invokeMethod(progress, "updateFile", Qt::QueuedConnection, Q_ARG(QString, label));

                auto cb = [&](size_t chunk) {
                    if (opState->load() != 0) return;
                    size_t current = processed.fetch_add(chunk) + chunk;
                    if (total_bytes > 0) {
                        int pct = std::min(100, (int)((current * 100) / total_bytes));
                        if (pct > last_pct.load()) {
                            last_pct.store(pct);
                            auto now = std::chrono::steady_clock::now();
                            QString timeStr = "Calculating remaining time...";
                            {
                                std::lock_guard<std::mutex> lock(eta_mtx);
                                double elapsed = std::chrono::duration<double>(now - last_time).count();
                                if (elapsed >= 0.5) {
                                    double instant_speed = (current - bytes_at_last_tick) / elapsed;
                                    smoothed_speed = (smoothed_speed == 0.0) ? instant_speed : (0.4 * instant_speed) + (0.6 * smoothed_speed);
                                    last_time = now;
                                    bytes_at_last_tick = current;
                                    if (smoothed_speed > 0) {
                                        double rb = std::max(0.0, (double)total_bytes - (double)current);
                                        int rs = (int)(rb / smoothed_speed);
                                        if (rs < 60) timeStr = QString("Time remaining: About %1 seconds").arg(rs);
                                        else if (rs < 3600) timeStr = QString("Time remaining: %1 min %2 sec").arg(rs / 60).arg(rs % 60);
                                        else timeStr = QString("Time remaining: %1 hr %2 min").arg(rs / 3600).arg((rs % 3600) / 60);
                                    }
                                }
                            }
                            QMetaObject::invokeMethod(progress, "updateProgress", Qt::QueuedConnection, Q_ARG(int, pct), Q_ARG(QString, timeStr));
                        }
                    }
                };

                try {
                    engine.StreamEncryptFile(file, file + ".enc", shred, should_compress, cb, opState);
                    files_done++;
                    PrintToTerminal(QString("[OK] Encrypted: %1").arg(qFilename));
                } catch (const std::exception& e) {
                    if (opState->load() != 2) {
                        files_failed++;
                        PrintToTerminal(QString("[FAIL] %1 - %2").arg(qFilename).arg(e.what()), "#ef4444");
                    }
                }
            }

            engine.TaskEnd();
            QMetaObject::invokeMethod(progress, "deleteLater", Qt::QueuedConnection);
            if (opState->load() == 2) PrintToTerminal("[SYSTEM] Operation manually cancelled.", "#ef4444");
            else {
                QString summary = QString("[SUCCESS] Locked %1 file(s).").arg(files_done);
                if (files_failed > 0) summary += QString("  (%1 failed - see above)").arg(files_failed);
                PrintToTerminal(summary, files_failed > 0 ? "#f59e0b" : "#22c55e");
            }
        }).detach();
    }

    void ProcessUnlock(QStringList files) {
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "A cryptographic process is already running."); return; }
        size_t total_bytes = 0;
        std::vector<std::string> valid_files;

        for (const QString& qf : files) {
            std::string f = qf.toStdString();
            if (!qf.endsWith(".enc", Qt::CaseInsensitive)) {
                PrintToTerminal(QString("[SKIP] Not an .enc vault file: %1").arg(QFileInfo(qf).fileName()), "#f59e0b");
                continue;
            }
            valid_files.push_back(f);
            // Multiply by 2 to accurately track Pass 1 (AEAD auth) + Pass 2 (plaintext write)
            try { total_bytes += (size_t)fs::file_size(f) * 2; } catch (...) {}
            PrintToTerminal(QString("[SYSTEM] Queued for Decryption: %1").arg(QFileInfo(qf).fileName()));
        }
        if (valid_files.empty()) { PrintToTerminal("[SYSTEM] No valid .enc files were queued.", "#f59e0b"); return; }
        if (!PreflightCheckETA(total_bytes)) return;

        engine.TaskStart();
        auto opState = std::make_shared<std::atomic<int>>(0);
        ProgressPopup* progress = new ProgressPopup("Decrypting Stream", opState, this);
        progress->setStyleSheet(this->styleSheet());
        progress->show();

        std::thread([this, valid_files, total_bytes, progress, opState]() {
            const int total_files = (int)valid_files.size();
            std::atomic<size_t> processed{0};
            std::atomic<int> last_pct{-1};
            int files_done = 0, files_failed = 0;
            auto last_time = std::chrono::steady_clock::now();
            double smoothed_speed = 0.0;
            size_t bytes_at_last_tick = 0;
            std::mutex eta_mtx;

            for (int fi = 0; fi < total_files; ++fi) {
                if (opState->load() == 2) break;
                const std::string& file = valid_files[(size_t)fi];
                QString qFilename = QFileInfo(QString::fromStdString(file)).fileName();
                std::string out_file = file.substr(0, file.length() - 4);

                if (fs::exists(out_file)) {
                    size_t skip_bytes = 0;
                    try { skip_bytes = (size_t)fs::file_size(file) * 2; } catch (...) {}
                    processed.fetch_add(skip_bytes);
                    PrintToTerminal(QString("[SKIP] %1 - destination already exists.").arg(qFilename), "#f59e0b");
                    continue;
                }

                QString label = QString("Verifying & Decrypting file %1 of %2: %3").arg(fi + 1).arg(total_files).arg(qFilename);
                QMetaObject::invokeMethod(progress, "updateFile", Qt::QueuedConnection, Q_ARG(QString, label));

                auto cb = [&](size_t chunk) {
                    if (opState->load() != 0) return;
                    size_t current = processed.fetch_add(chunk) + chunk;
                    if (total_bytes > 0) {
                        int pct = std::min(100, (int)((current * 100) / total_bytes));
                        if (pct > last_pct.load()) {
                            last_pct.store(pct);
                            auto now = std::chrono::steady_clock::now();
                            QString timeStr = "Calculating remaining time...";
                            {
                                std::lock_guard<std::mutex> lock(eta_mtx);
                                double elapsed = std::chrono::duration<double>(now - last_time).count();
                                if (elapsed >= 0.5) {
                                    double instant_speed = (current - bytes_at_last_tick) / elapsed;
                                    smoothed_speed = (smoothed_speed == 0.0) ? instant_speed : (0.4 * instant_speed) + (0.6 * smoothed_speed);
                                    last_time = now;
                                    bytes_at_last_tick = current;
                                    if (smoothed_speed > 0) {
                                        double rb = std::max(0.0, (double)total_bytes - (double)current);
                                        int rs = (int)(rb / smoothed_speed);
                                        if (rs < 60) timeStr = QString("Time remaining: About %1 seconds").arg(rs);
                                        else if (rs < 3600) timeStr = QString("Time remaining: %1 min %2 sec").arg(rs / 60).arg(rs % 60);
                                        else timeStr = QString("Time remaining: %1 hr %2 min").arg(rs / 3600).arg((rs % 3600) / 60);
                                    }
                                }
                            }
                            QMetaObject::invokeMethod(progress, "updateProgress", Qt::QueuedConnection, Q_ARG(int, pct), Q_ARG(QString, timeStr));
                        }
                    }
                };

                try {
                    engine.StreamDecryptFile(file, out_file, cb, opState);
                    files_done++;
                    PrintToTerminal(QString("[OK] Restored: %1").arg(QFileInfo(QString::fromStdString(out_file)).fileName()));
                } catch (const std::exception& e) {
                    if (opState->load() != 2) {
                        files_failed++;
                        PrintToTerminal(QString("[FAIL] %1 - %2").arg(qFilename).arg(e.what()), "#ef4444");
                    }
                }
            }

            engine.TaskEnd();
            QMetaObject::invokeMethod(progress, "deleteLater", Qt::QueuedConnection);
            if (opState->load() == 2) PrintToTerminal("[SYSTEM] Decryption manually cancelled.", "#ef4444");
            else {
                QString summary = QString("[SUCCESS] Restored %1 file(s).").arg(files_done);
                if (files_failed > 0) summary += QString("  (%1 failed - see above)").arg(files_failed);
                PrintToTerminal(summary, files_failed > 0 ? "#f59e0b" : "#22c55e");
            }
        }).detach();
    }

    void EncryptText() {
        if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
        if (inputText->toPlainText().trimmed().isEmpty()) return;
        outputText->clear();
        engine.TaskStart();
        std::string msg = inputText->toPlainText().toStdString();
        std::thread([this, msg = std::move(msg)]() mutable {
            try {
                std::vector<uint8_t> plain(msg.begin(), msg.end());
                SecureScrubMemory(&msg[0], msg.size());
                std::vector<uint8_t> payload = engine.CoreEncryptMemory(plain);
                SecureScrubMemory(plain.data(), plain.size());
                PrintToTerminal(QString::fromStdString(Base64UrlEncode(payload)), "#22c55e");
            } catch (...) {
                PrintToTerminal("[FATAL ERROR] Encryption failed.", "#ef4444");
            }
            engine.TaskEnd();
        }).detach();
        if (checkBurn->isChecked()) inputText->clear();
    }

    void DecryptText() {
        if (!engine.IsArmed()) { QMessageBox::warning(this, "Locked", "System not armed."); return; }
        if (engine.IsBusy()) { QMessageBox::warning(this, "Vault Busy", "System is busy processing another task."); return; }
        if (inputText->toPlainText().trimmed().isEmpty()) return;
        outputText->clear();
        engine.TaskStart();
        QString cleanInput = inputText->toPlainText().remove(QRegularExpression("\\s+"));
        while (cleanInput.length() % 4 != 0) cleanInput.append('=');
        std::string raw_b64 = cleanInput.toStdString();
        std::thread([this, raw_b64 = std::move(raw_b64)]() {
            try {
                std::vector<uint8_t> payload = Base64UrlDecode(raw_b64);
                std::vector<uint8_t> plain = engine.CoreDecryptMemory(payload);
                QString outText = QString::fromUtf8(reinterpret_cast<const char*>(plain.data()), (int)plain.size());
                SecureScrubMemory(plain.data(), plain.size());
                PrintToTerminal(outText, "#22c55e");
            } catch (const std::exception& ex) {
                PrintToTerminal(QString("[FATAL ERROR] %1").arg(ex.what()), "#ef4444");
            }
            engine.TaskEnd();
        }).detach();
        if (checkBurn->isChecked()) inputText->clear();
    }
};

int main(int argc, char *argv[]) {
    QApplication app(argc, argv);
    EnervoWindow window;
    window.showMaximized();
    return app.exec();
}

#include "main.moc"
