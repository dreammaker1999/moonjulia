///|
/// ANSI color specification accepted by JuliaSyntax `_printstyled`.
pub(all) enum AnsiColor {
  NamedColor(String)
  IndexedColor(Int32)
  RgbColor(Int32, Int32, Int32)
}

///|
fn ansi_named_code(name : String) -> Int32? {
  match name {
    "black" => Some(30)
    "red" => Some(31)
    "green" => Some(32)
    "yellow" => Some(33)
    "blue" => Some(34)
    "magenta" => Some(35)
    "cyan" => Some(36)
    "white" => Some(37)
    "light_black" => Some(90)
    "light_red" => Some(91)
    "light_green" => Some(92)
    "light_yellow" => Some(93)
    "light_blue" => Some(94)
    "light_magenta" => Some(95)
    "light_cyan" => Some(96)
    "light_white" => Some(97)
    _ => None
  }
}

///|
/// JuliaSyntax `_printstyled(io, text)`: colorized text with optional OSC 8
/// hyperlink.  Newline-separated lines are styled and reset independently.
pub fn print_styled(
  text : String,
  fgcolor~ : AnsiColor? = None,
  bgcolor~ : AnsiColor? = None,
  href~ : String? = None,
) -> String {
  if fgcolor is None && bgcolor is None && href is None {
    return text
  }
  let mut colcode = ""
  match fgcolor {
    Some(NamedColor(name)) =>
      match ansi_named_code(name) {
        Some(code) => colcode += "\u{001b}[" + code.to_string() + "m"
        None => abort("Invalid ansi color \{name}")
      }
    Some(IndexedColor(n)) if n >= 0 && n <= 255 =>
      colcode += "\u{001b}[38;5;" + n.to_string() + "m"
    Some(RgbColor(r, g, b)) if r >= 0 &&
      r <= 255 &&
      g >= 0 &&
      g <= 255 &&
      b >= 0 &&
      b <= 255 =>
      colcode += "\u{001b}[38;2;" +
        r.to_string() +
        ";" +
        g.to_string() +
        ";" +
        b.to_string() +
        "m"
    Some(_) => abort("Invalid ansi foreground color")
    None => ()
  }
  match bgcolor {
    Some(NamedColor(name)) =>
      match ansi_named_code(name) {
        Some(code) => colcode += "\u{001b}[" + (code + 10).to_string() + "m"
        None => abort("Invalid ansi color \{name}")
      }
    Some(IndexedColor(n)) if n >= 0 && n <= 255 =>
      colcode += "\u{001b}[48;5;" + n.to_string() + "m"
    Some(RgbColor(r, g, b)) if r >= 0 &&
      r <= 255 &&
      g >= 0 &&
      g <= 255 &&
      b >= 0 &&
      b <= 255 =>
      colcode += "\u{001b}[48;2;" +
        r.to_string() +
        ";" +
        g.to_string() +
        ";" +
        b.to_string() +
        "m"
    Some(_) => abort("Invalid ansi background color")
    None => ()
  }
  let colreset = "\u{001b}[0;0m"
  let lines = text.split("\n")
  let mut out = ""
  for i, linepart in lines {
    if i > 0 {
      out += "\n"
    }
    let mut line = colcode + linepart.to_string() + colreset
    match href {
      Some(url) =>
        line = "\u{001b}]8;;" +
          url +
          "\u{001b}\\" +
          line +
          "\u{001b}]8;;\u{001b}\\"
      None => ()
    }
    out += line
  }
  out
}
