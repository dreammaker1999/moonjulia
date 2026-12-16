///|
extern "c" fn julia_stdio_binary_ffi() = "julia_toolchain_stdio_binary"

///|
#borrow(buffer)
extern "c" fn julia_stdin_read_ffi(
  buffer : Bytes,
  offset : Int32,
  length : Int32,
) -> Int32 = "julia_toolchain_stdin_read"

///|
#borrow(buffer)
extern "c" fn julia_stdout_write_ffi(
  buffer : Bytes,
  offset : Int32,
  length : Int32,
) -> Int32 = "julia_toolchain_stdout_write"

///|
fn stdin_read_exact(length : Int32) -> Bytes? {
  let bytes = Bytes::make(length, 0)
  let mut offset = 0
  while offset < length {
    let count = julia_stdin_read_ffi(bytes, offset, length - offset)
    if count < 0 {
      return None
    }
    if count == 0 {
      if offset == 0 {
        return None
      }
      return None
    }
    offset += count
  }
  Some(bytes)
}

///|
fn stdin_read_some() -> Bytes? {
  julia_stdio_binary_ffi()
  let bytes = Bytes::make(4096, 0)
  let count = julia_stdin_read_ffi(bytes, 0, bytes.length())
  if count <= 0 {
    return None
  }
  Some(bytes[0:count].to_bytes())
}

///|
fn stdout_write_all(bytes : Bytes) -> Unit {
  let mut offset = 0
  while offset < bytes.length() {
    let written = julia_stdout_write_ffi(bytes, offset, bytes.length() - offset)
    if written <= 0 {
      return
    }
    offset += written
  }
}
