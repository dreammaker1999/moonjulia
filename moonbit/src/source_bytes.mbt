///|
/// UTF-8 source bytes. All public offsets are byte offsets with an exclusive
/// end, unlike Julia's one-based inclusive ranges.
pub(all) struct SourceBytes {
  bytes : Bytes
}

///|
pub fn SourceBytes::new(text : String) -> SourceBytes {
  SourceBytes::{ bytes: @utf8.encode(text[:]), }
}

///|
pub fn SourceBytes::from_bytes(bytes : Bytes) -> SourceBytes {
  SourceBytes::{ bytes, }
}

///|
pub fn SourceBytes::length(self : SourceBytes) -> Int32 {
  self.bytes.length()
}

///|
pub fn SourceBytes::byte(self : SourceBytes, index : Int32) -> Int32 {
  match self.bytes.get(index) {
    Some(b) => b.to_int()
    None => -1
  }
}

///|
/// Decode the code point at `index`, returning `(cp, width)`. Invalid input
/// returns `(-2, 1)` and end of input returns `(-1, 0)`.
pub fn SourceBytes::decode_at(
  self : SourceBytes,
  index : Int32,
) -> (Int32, Int32) {
  let b0 = self.byte(index)
  if b0 < 0 {
    return (-1, 0)
  }
  if b0 < 0x80 {
    return (b0, 1)
  }
  let needed = if b0 >= 0xC2 && b0 <= 0xDF {
    2
  } else if b0 >= 0xE0 && b0 <= 0xEF {
    3
  } else if b0 >= 0xF0 && b0 <= 0xF4 {
    4
  } else {
    return (-2, 1)
  }
  if index + needed > self.length() {
    return (-2, 1)
  }
  let b1 = self.byte(index + 1)
  let b2 = if needed >= 3 { self.byte(index + 2) } else { 0x80 }
  let b3 = if needed == 4 { self.byte(index + 3) } else { 0x80 }
  if b1 < 0x80 ||
    b1 > 0xBF ||
    (needed >= 3 && (b2 < 0x80 || b2 > 0xBF)) ||
    (needed == 4 && (b3 < 0x80 || b3 > 0xBF)) {
    return (-2, 1)
  }
  let mut cp = 0
  let mut valid = true
  if needed == 2 {
    cp = ((b0 & 0x1F) << 6) | (b1 & 0x3F)
    valid = cp >= 0x80
  } else if needed == 3 {
    cp = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
    valid = cp >= 0x800 && !(cp >= 0xD800 && cp <= 0xDFFF)
  } else {
    cp = ((b0 & 0x07) << 18) |
      ((b1 & 0x3F) << 12) |
      ((b2 & 0x3F) << 6) |
      (b3 & 0x3F)
    valid = cp >= 0x10000 && cp <= 0x10FFFF
  }
  if valid {
    (cp, needed)
  } else {
    (-2, 1)
  }
}

///|
pub fn SourceBytes::slice(
  self : SourceBytes,
  start : Int32,
  end : Int32,
) -> String {
  let a = if start < 0 { 0 } else { start }
  let b = if end > self.length() { self.length() } else { end }
  if a >= b {
    ""
  } else {
    @utf8.decode_lossy(self.bytes.unsafe_view(start=a, end=b))
  }
}

///|
fn is_hex_codepoint(c : Int32) -> Bool {
  (c >= 48 && c <= 57) || (c >= 65 && c <= 70) || (c >= 97 && c <= 102)
}

///|
fn is_ascii_digit_codepoint(c : Int32) -> Bool {
  c >= 48 && c <= 57
}
