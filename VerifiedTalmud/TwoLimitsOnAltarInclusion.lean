import VerifiedTalmud.Catalog
/-! 21a:8–9. Use actual ordinal position. Compare only the ninth and tenth without extending the conclusion to other statuses. Assume an otherwise qualified firstborn offering or its substitute. Test this exclusion alone. -/
namespace Talmud.TwoLimitsOnAltarInclusion
open Catalog

def paragraph8 : List String := ["אלא", "מאי", "שנא", "תשיעי", "דלא", "קמיבעיא", "לך", "דרחמנא", "מעטיה", "(ויקרא", "כז,", "לב)", "עשירי", "להוציא", "התשיעי"]
def paragraph9 : List String := ["ה\"נ", "רחמנא", "מעטינהו", "(במדבר", "יח,", "יז)", "לא", "תפדה", "קדש", "הם", "הם", "קריבין", "ואין", "תמורתן", "קריבה"]

def words : List String := paragraph8 ++ paragraph9
abbrev tenth (position : Nat) : Prop := position = 10
abbrev original (substitute : Bool) := !substitute

theorem textualCase (n : Nat) :
    ((words.drop 12).take 3 = ["עשירי", "להוציא", "התשיעי"]) ∧
    (n = 9 ∨ n = 10 → (¬ tenth n ↔ n = 9)) := by
  refine ⟨by decide, ?_⟩
  unfold tenth
  omega

theorem consequence (s : Bool) :
    ((words.drop 25).take 5 = ["הם", "קריבין", "ואין", "תמורתן", "קריבה"]) ∧
    (original s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoLimitsOnAltarInclusion
