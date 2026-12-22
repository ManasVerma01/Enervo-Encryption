cmake_minimum_required(VERSION 3.16)
project(EnervoVault CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_AUTOMOC ON)
set(CMAKE_AUTOUIC ON)
set(CMAKE_AUTORCC ON)

# Tell CMake to look in this root folder for ALL Qt6 modules and tools
set(CMAKE_PREFIX_PATH "C:/Qt/6.7.2/msvc2019_64" ${CMAKE_PREFIX_PATH})

# Grab the cryptography and image libraries from vcpkg
find_package(OpenSSL REQUIRED)
find_package(PNG REQUIRED)
find_package(ZLIB REQUIRED)
find_package(Qt6 COMPONENTS Widgets REQUIRED)

# Build the app (WIN32 hides the black CMD console)
add_executable(EnervoVault WIN32 main.cpp)

target_link_libraries(EnervoVault PRIVATE 
    OpenSSL::SSL 
    OpenSSL::Crypto 
    PNG::PNG
    ZLIB::ZLIB
    Qt6::Widgets
)