# Enervo Encryption

A local-first C++ desktop encryption and file-security application built with CMake.

## Features
- Local file encryption and decryption with zero cloud or telemetry dependencies
- Multi-round onion cipher workflow
- Standalone Windows build distributed via GitHub Releases

## Download (Windows)
Grab `EnervoVault_Standalone.exe` (20.1 MB) from the [v1.0.0 Release](https://github.com/ManasVerma01/Enervo-Encryption/releases/tag/v1.0.0) and run it directly.

> Because the binary is unsigned, Windows SmartScreen or Smart App Control may warn on first launch (**More info -> Run anyway**), or you can build from source below.

## Build from Source
1. Clone the repository:
   ```bash
   git clone [https://github.com/ManasVerma01/Enervo-Encryption.git](https://github.com/ManasVerma01/Enervo-Encryption.git)
   cd Enervo-Encryption
   cmake -B build
cmake --build build --config Release
