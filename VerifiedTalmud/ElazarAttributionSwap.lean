import VerifiedTalmud.Catalog
/-! 39a:5–7. Record the two alignments as stated. The identification of Rabbi Elazar as the amora rests on his pairing with Rabbi Yose son of Rabbi Ḥanina. Reversal exchanges the two alignments. The Gemara also offers an answer that keeps the original report. -/
namespace Talmud.ElazarAttributionSwap
open Catalog

def paragraph5 : List String := ["איתמר", "משמיה", "דר'", "אלעזר", "כוותיה", "דרבא", "ואיתמר", "משמיה", "דרבי", "יוסי", "ברבי", "חנינא", "כוותיה", "דאביי"]
def paragraph6 : List String := ["ומי", "אמר", "רבי", "אלעזר", "הכי", "והא", "אמר", "רבי", "אלעזר", "מאמר", "לב\"ש", "אינה", "קונה", "אלא", "לדחות", "בצרה", "בלבד"]
def paragraph7 : List String := ["איפוך", "ואי", "בעית", "אימא", "לעולם", "לא", "תיפוך", "אמר", "לך", "רבי", "אלעזר", "כי", "אמרי", "אנא", "דלא", "סגי", "לה", "בגט", "אלא", "דבעי", "נמי", "חליצה", "לחלוק", "בנכסים", "דלא", "קני", "מי", "אמרי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev sidesWith (p : Person) : Option Person := if p = «rabbi-elazar-b-pedat» then some «rava» else if p = «rabbi-yose-b-chanina» then some «abaye» else none
abbrev swapped (p : Person) : Option Person := if p = «rabbi-elazar-b-pedat» then some «abaye» else if p = «rabbi-yose-b-chanina» then some «rava» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["דרבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 9).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «abaye» then decide ((words.drop 13).take 1 = ["דאביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 14 = ["איתמר", "משמיה", "דר'", "אלעזר", "כוותיה", "דרבא", "ואיתמר", "משמיה", "דרבי", "יוסי", "ברבי", "חנינא", "כוותיה", "דאביי"]) ∧
    (sidesWith «rabbi-elazar-b-pedat» = some «rava» ∧ sidesWith «rabbi-yose-b-chanina» = some «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 1 = ["איפוך"]) ∧
    (sidesWith «rabbi-elazar-b-pedat» = swapped «rabbi-yose-b-chanina» ∧ sidesWith «rabbi-yose-b-chanina» = swapped «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarAttributionSwap
