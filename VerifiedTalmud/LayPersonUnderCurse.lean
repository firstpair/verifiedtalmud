import VerifiedTalmud.Catalog
/-! 29a:4–5. Not stricter. He Who punished. -/
namespace Talmud.LayPersonUnderCurse
open Catalog

def paragraph4 : List String := ["אמאי", "ה\"נ", "נימא", "לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש"]
def paragraph5 : List String := ["אטו", "הדיוט", "לאו", "במי", "שפרע", "קאי:"]

def words : List String := paragraph4 ++ paragraph5
abbrev curse5505 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["לא", "יהא", "כח", "הדיוט", "חמור", "מהקדש"]) ∧
    (curse5505 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["אטו", "הדיוט", "לאו", "במי", "שפרע", "קאי:"]) ∧
    (curse5505 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LayPersonUnderCurse
