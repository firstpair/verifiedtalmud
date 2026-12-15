import VerifiedTalmud.Catalog
/-! 17a:10–11. Rabbi Yehuda reads every term as exclusionary, so curses that come on account of blessings are excluded. The first flag is that Rabbi Yehuda’s reading is followed; the second that the letter heh amplifies. Rabbi Meir takes one heh as amplifying and another as limiting; the answer is that a heh beside an amplifier amplifies. The first flag is that the heh stands beside an amplifier; the second that Rabbi Meir’s method is followed. -/
namespace Talmud.MeirAndYehudaOnTheCurses
open Catalog

def paragraph10 : List String := ["ור'", "יהודה", "כולהו", "במיעוטי", "דריש", "להו", "אלות", "אלות", "ממש", "האלות", "למעוטי", "קללות", "הבאות", "מחמת", "ברכות", "אלה", "למעוטי", "קללות", "שבמשנה", "תורה", "האלה", "למעוטי", "צוואות", "וקבלות"]
def paragraph11 : List String := ["ורבי", "מאיר", "מ\"ש", "האי", "ה\"י", "דמרבי", "ביה", "ומאי", "שנא", "האי", "ה\"י", "דמעיט", "ביה"]

def words : List String := paragraph10 ++ paragraph11
abbrev curseIncluded (yehuda amplifyingHeh : Bool) : Bool := !yehuda && amplifyingHeh
abbrev hehAmplifies (nearAmplifier : Bool) (meir : Bool) : Bool := meir && nearAmplifier

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ור'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 24).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["ור'", "יהודה", "כולהו", "במיעוטי", "דריש", "להו"]) ∧
    (curseIncluded true h = false ∧ curseIncluded false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 7 = ["ורבי", "מאיר", "מ\"ש", "האי", "ה\"י", "דמרבי", "ביה"]) ∧
    (hehAmplifies true true = true ∧ hehAmplifies false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeirAndYehudaOnTheCurses
