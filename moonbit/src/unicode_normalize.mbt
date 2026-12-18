///|
/// JuliaSyntax `normalize_identifier`: utf8proc NFC composition plus Julia's
/// custom character substitutions (utf8proc_custom_func).  The canonical
/// tables live in `unicode_normalization_generated.mbt`; Hangul jamo is handled
/// algorithmically as required by Unicode canonical composition.
pub fn normalize_identifier(text : String) -> String {
  if text.is_empty() {
    return text
  }
  let mut ascii = true
  for c in text {
    if c.to_int() >= 0x80 {
      ascii = false
      break
    }
  }
  if ascii {
    return text
  }
  let decomposed : Array[Int32] = []
  for c in text {
    unicode_decompose_recursive(julia_char_transform(c.to_int()), decomposed)
  }
  unicode_canonical_order(decomposed)
  let composed = unicode_compose(decomposed)
  let mut out = ""
  for cp in composed {
    out += Int32::unsafe_to_char(cp).to_string()
  }
  out
}

///|
/// Julia's utf8proc_custom_func from src/julia/literal_parsing.jl.
fn julia_char_transform(cp : Int32) -> Int32 {
  if cp == 0x025B {
    0x03B5
  } else if cp == 0x00B5 {
    0x03BC
  } else if cp == 0x00B7 {
    0x22C5
  } else if cp == 0x0387 {
    0x22C5
  } else if cp == 0x2212 {
    0x002D
  } else if cp == 0x210F {
    0x0127
  } else {
    cp
  }
}

///|
fn unicode_cp_index(cps : Array[Int32], cp : Int32) -> Int32 {
  let mut lo = 0
  let mut hi = cps.length() - 1
  while lo <= hi {
    let mid = (lo + hi) >> 1
    let v = cps[mid]
    if v == cp {
      return mid
    } else if v < cp {
      lo = mid + 1
    } else {
      hi = mid - 1
    }
  }
  -1
}

///|
fn unicode_canonical_decomposition(cp : Int32) -> Array[Int32]? {
  let idx = unicode_cp_index(unicode_decomp_cps, cp)
  if idx >= 0 {
    let lo = unicode_decomp_offsets[idx]
    let hi = unicode_decomp_offsets[idx + 1]
    let out : Array[Int32] = []
    let mut i = lo
    while i < hi {
      out.push(unicode_decomp_data[i])
      i += 1
    }
    return Some(out)
  }
  // Unicode Hangul syllable decomposition (not listed in UnicodeData.txt).
  if cp >= 0xAC00 && cp <= 0xD7A3 {
    let sindex = cp - 0xAC00
    let l = 0x1100 + sindex / 588
    let v = 0x1161 + sindex % 588 / 28
    let tindex = sindex % 28
    let out = [l, v]
    if tindex > 0 {
      out.push(0x11A7 + tindex)
    }
    return Some(out)
  }
  None
}

///|
fn unicode_decompose_recursive(cp : Int32, out : Array[Int32]) -> Unit {
  match unicode_canonical_decomposition(cp) {
    Some(parts) =>
      for p in parts {
        unicode_decompose_recursive(p, out)
      }
    None => out.push(cp)
  }
}

///|
fn unicode_combining_class(cp : Int32) -> Int32 {
  let idx = unicode_cp_index(unicode_ccc_cps, cp)
  if idx >= 0 {
    unicode_ccc_values[idx]
  } else {
    0
  }
}

///|
/// Stable canonical ordering (UAX #15): non-starters are reordered by their
/// combining class without crossing a starter or a mark with lower class.
fn unicode_canonical_order(cps : Array[Int32]) -> Unit {
  let mut i = 1
  while i < cps.length() {
    let cc = unicode_combining_class(cps[i])
    if cc > 0 {
      let mut j = i
      while j > 0 {
        let prev_cc = unicode_combining_class(cps[j - 1])
        if prev_cc == 0 || prev_cc <= cc {
          break
        }
        let tmp = cps[j - 1]
        cps[j - 1] = cps[j]
        cps[j] = tmp
        j -= 1
      }
    }
    i += 1
  }
}

///|
fn unicode_compose_pair(a : Int32, b : Int32) -> Int32? {
  // Hangul jamo composition, algorithmically.
  if a >= 0x1100 && a <= 0x1112 && b >= 0x1161 && b <= 0x1175 {
    let lindex = a - 0x1100
    let vindex = b - 0x1161
    return Some(0xAC00 + (lindex * 21 + vindex) * 28)
  }
  if a >= 0xAC00 &&
    a <= 0xD7A3 &&
    (a - 0xAC00) % 28 == 0 &&
    b >= 0x11A8 &&
    b <= 0x11C2 {
    return Some(a + b - 0x11A7)
  }
  let pairs = unicode_compose_pairs
  let mut lo = 0
  let mut hi = pairs.length() - 1
  while lo <= hi {
    let mid = (lo + hi) >> 1
    let (x, y, z) = pairs[mid]
    if x == a && y == b {
      return Some(z)
    } else if x < a || (x == a && y < b) {
      lo = mid + 1
    } else {
      hi = mid - 1
    }
  }
  None
}

///|
fn unicode_compose(cps : Array[Int32]) -> Array[Int32] {
  let out : Array[Int32] = []
  // Index of the most recent starter in `out`.
  let mut starter_pos = -1
  for cp in cps {
    let cc = unicode_combining_class(cp)
    let mut composed = false
    if starter_pos >= 0 {
      // UAX #15: the starter can combine with this mark only if no other
      // character blocks it, i.e. the last character in the output is the
      // starter or has a lower combining class.
      let can_compose = out.length() == starter_pos + 1 ||
        cc > unicode_combining_class(out[out.length() - 1])
      if can_compose {
        match unicode_compose_pair(out[starter_pos], cp) {
          Some(c) => {
            out[starter_pos] = c
            composed = true
          }
          None => ()
        }
      }
    }
    if !composed {
      if cc == 0 {
        starter_pos = out.length()
      }
      out.push(cp)
    }
  }
  out
}
