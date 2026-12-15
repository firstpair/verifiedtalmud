import VerifiedTalmud.Catalog
/-! 60a:4–5. The first flag says the item can become ritually impure, the second that it is worn. Rav Yosef says a woman gathers her hair with the needle, so it is a vessel that can become impure, and she may not go out with it. Abaye replies that the needle would then be like a garter that cannot become impure, and so would be permitted. -/
namespace Talmud.NeedleThatGathersHair
open Catalog

def paragraph4 : List String := ["ולא", "במחט", "שאינה", "נקובה:", "למאי", "חזיא", "אמר", "רב", "יוסף", "הואיל", "ואשה", "אוגרת", "בה", "שערה"]
def paragraph5 : List String := ["א\"ל", "אביי", "ותהוי", "כבירית", "טהורה", "ותשתרי"]

def words : List String := paragraph4 ++ paragraph5
abbrev permittedOut (receivesImpurity worn : Bool) : Bool := worn && !receivesImpurity

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["הואיל", "ואשה", "אוגרת", "בה", "שערה"]) ∧
    (permittedOut true w = false ∧ permittedOut false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["ותהוי", "כבירית", "טהורה", "ותשתרי"]) ∧
    (permittedOut false true = true ∧ permittedOut true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleThatGathersHair
