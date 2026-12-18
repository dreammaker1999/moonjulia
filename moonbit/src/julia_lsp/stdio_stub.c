#include <stdio.h>
#include <stdint.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#else
#include <unistd.h>
#endif
#include <moonbit.h>

MOONBIT_FFI_EXPORT
void julia_toolchain_stdio_binary(void) {
#ifdef _WIN32
  _set_fmode(_O_BINARY);
  _setmode(_fileno(stdin), _O_BINARY);
  _setmode(_fileno(stdout), _O_BINARY);
#endif
}

MOONBIT_FFI_EXPORT
int32_t julia_toolchain_stdin_read(moonbit_bytes_t buffer, int32_t offset, int32_t length) {
  if (buffer == NULL || offset < 0 || length < 0) {
    return -1;
  }
  uint8_t *base = (uint8_t *)buffer;
#ifdef _WIN32
  int count = _read(_fileno(stdin), base + offset, (unsigned int)length);
#else
  ssize_t count = read(fileno(stdin), base + offset, (size_t)length);
#endif
  if (count < 0) {
    return -1;
  }
  return (int32_t)count;
}

MOONBIT_FFI_EXPORT
int32_t julia_toolchain_stdout_write(moonbit_bytes_t buffer, int32_t offset, int32_t length) {
  if (buffer == NULL || offset < 0 || length < 0) {
    return -1;
  }
  uint8_t *base = (uint8_t *)buffer;
  size_t count = fwrite(base + offset, 1, (size_t)length, stdout);
  fflush(stdout);
  return (int32_t)count;
}
