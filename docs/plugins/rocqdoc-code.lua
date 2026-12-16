-- Clean up the code in rocqdoc output:
--   1. mark Waterproof tactic syntax (see below),
--   2. move rocqdoc's token kinds from title="..." (which browsers show as
--      a tooltip: "var", "binder", ...) to data-kind="...",
--   3. trim blank lines at the start and end of code blocks and drop the
--      code blocks that are left empty.
--
-- 1. Waterproof syntax.
-- rocqdoc does not know Waterproof notations: every word of
-- "We need to show that" becomes <span class="id" title="var">We</span> ...
-- We replace each known phrase (a run of such spans separated by single
-- spaces) with <span class="wp">We need to show that</span>.
--
-- soupault's Lua has no gsub and Regex.replace_all has no back-references,
-- so phrases are fixed word lists and the replacement is the literal phrase.
-- Longer phrases come first, so "We need to show that" wins over
-- "We need to show".

phrases = {
  -- vernacular commands
  "Waterproof Enable Automation", "Waterproof Disable Automation",
  "Waterproof Register Expand", "Waterproof",
  -- leading phrases
  "We need to show that", "We need to show",
  "We need to verify that", "We need to verify",
  "We conclude that", "We conclude",
  "We claim that", "We claim",
  "We argue by contradiction", "We argue by contraposition",
  "We first show the base case", "We now show the induction step",
  "We use induction on",
  "We prove both directions", "We prove both statements", "We prove both",
  "We show both directions", "We show both statements", "We show both",
  "We first define",
  "It holds that", "It holds",
  "It suffices to show that", "It suffices to show",
  "It follows that", "It follows",
  "Assume that", "Assume",
  "Obtain such an", "Obtain such a", "Obtain such", "Obtain",
  "Expand the definition of", "Expand All", "Expand",
  "To show that", "To show", "To verify",
  "By magic", "By", "Since", "Because", "Take", "Choose", "Indeed",
  "Define", "Case", "Either", "Use", "Contradiction", "Help",
  -- phrases in the middle of a sentence (after By / Since / Because)
  "it holds that", "it holds",
  "it suffices to show that", "it suffices to show",
  "we conclude that", "we conclude",
  "according to", "both", "either"
}

word_open = "<span class=\"id\" title=\"[a-z]+\">"
word_close = "</span>"

function phrase_regex(phrase)
  local inner = Regex.replace_all(phrase, " ", word_close .. " " .. word_open)
  return word_open .. inner .. word_close
end

main = HTML.select_one(page, "#main")
if main then
  local html = HTML.inner_html(main)

  -- 1.
  local i = 1
  while phrases[i] do
    html = Regex.replace_all(html, phrase_regex(phrases[i]),
                             "<span class=\"wp\">" .. phrases[i] .. "</span>")
    i = i + 1
  end

  -- 2.
  html = Regex.replace_all(html, "class=\"id\" title=\"", "class=\"id\" data-kind=\"")

  -- 3. Blank = whitespace, <br> and non-breaking spaces (as entity or UTF-8).
  local blank = "(\\s|<br\\s*/?>|&nbsp;|\194\160)*"
  -- At the start only whole blank lines go, to keep the indentation.
  local blank_lines = "(\\s|(&nbsp;|\194\160)*<br\\s*/?>)*"
  html = Regex.replace_all(html, "<div class=\"code\">" .. blank_lines, "<div class=\"code\">")
  html = Regex.replace_all(html, "<br\\s*/?>" .. blank .. "</div>", "</div>")
  html = Regex.replace_all(html, "<div class=\"code\"></div>", "")

  HTML.replace_content(main, HTML.parse(html))
end
