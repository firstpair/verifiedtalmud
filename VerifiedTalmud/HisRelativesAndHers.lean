import VerifiedTalmud.Catalog
/-! 76a:10. The first flag says whether the relative is hers; the second whether she is a mother. The same non-distinction applies to hers. -/
namespace Talmud.HisRelativesAndHers
open Catalog

def words : List String := ["אלא", "מה", "הוא", "לא", "חלקת", "בו", "בין", "אמו", "לכלתו", "אף", "היא", "לא", "תחלוק", "בה", "בין", "אמה", "לכלתה", "ולמ\"ד", "שרפה", "חמורה", "מהאי", "קושיא", "לא", "נידונין"]

abbrev penalty2394 (hers mother : Bool) : Nat := if hers then 2 else 1

theorem textualCase (m : Bool) :
    ((words.drop 1).take 8 = ["מה", "הוא", "לא", "חלקת", "בו", "בין", "אמו", "לכלתו"]) ∧
    (penalty2394 false m = penalty2394 false true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 9).take 8 = ["אף", "היא", "לא", "תחלוק", "בה", "בין", "אמה", "לכלתה"]) ∧
    (penalty2394 true m = penalty2394 true true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HisRelativesAndHers
