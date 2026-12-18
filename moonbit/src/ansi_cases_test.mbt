///|
/// Tests converted from JuliaSyntax test/utils.jl `_printstyled`.
test "ansi print_styled colors and links" {
  let esc = "\u{001b}"
  assert_eq(
    @julia_syntax.print_styled("XX", fgcolor=Some(NamedColor("red"))),
    esc + "[31mXX" + esc + "[0;0m",
  )
  assert_eq(
    @julia_syntax.print_styled("XX", fgcolor=Some(IndexedColor(42))),
    esc + "[38;5;42mXX" + esc + "[0;0m",
  )
  assert_eq(
    @julia_syntax.print_styled("XX", fgcolor=Some(RgbColor(10, 100, 200))),
    esc + "[38;2;10;100;200mXX" + esc + "[0;0m",
  )
  assert_eq(
    @julia_syntax.print_styled("XX", bgcolor=Some(NamedColor("red"))),
    esc + "[41mXX" + esc + "[0;0m",
  )
  assert_eq(
    @julia_syntax.print_styled("XX", bgcolor=Some(IndexedColor(42))),
    esc + "[48;5;42mXX" + esc + "[0;0m",
  )
  assert_eq(
    @julia_syntax.print_styled("XX", bgcolor=Some(RgbColor(10, 100, 200))),
    esc + "[48;2;10;100;200mXX" + esc + "[0;0m",
  )
  let url = "https://www.example.com"
  assert_eq(
    @julia_syntax.print_styled("XX", href=Some(url)),
    esc +
    "]8;;" +
    url +
    esc +
    "\\" +
    "XX" +
    esc +
    "[0;0m" +
    esc +
    "]8;;" +
    esc +
    "\\",
  )
  assert_eq(
    @julia_syntax.print_styled(
      "XX",
      fgcolor=Some(NamedColor("red")),
      bgcolor=Some(NamedColor("green")),
      href=Some(url),
    ),
    esc +
    "]8;;" +
    url +
    esc +
    "\\" +
    esc +
    "[31m" +
    esc +
    "[42mXX" +
    esc +
    "[0;0m" +
    esc +
    "]8;;" +
    esc +
    "\\",
  )
}
