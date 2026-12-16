import VerifiedTalmud.Catalog
/-! 121b:12. Compare any two tribes without assuming equal populations. Under the first proposal neither tribal total can exceed the other. With a common positive unit of land, equality of totals requires equal population. This compares the proposals before the proof on 122a. -/
namespace Talmud.TribalSharesOrIndividualShares
open Catalog

def words : List String := ["איבעיא", "להו", "ארץ", "ישראל", "לשבטים", "איפלוג", "או", "דלמא", "לקרקף", "גברי", "איפלוג"]

abbrev equalTribes486 (a b : Nat) := a = b
abbrev perHead486 (population unit : Nat) := population * unit

theorem textualCase (a b : Nat) :
    ((words.drop 2).take 4 = ["ארץ", "ישראל", "לשבטים", "איפלוג"]) ∧
    (equalTribes486 a b ↔ ¬ a < b ∧ ¬ b < a) := by
  refine ⟨by decide, ?_⟩
  unfold equalTribes486
  omega

theorem consequence (a b u : Nat) :
    ((words.drop 6).take 5 = ["או", "דלמא", "לקרקף", "גברי", "איפלוג"]) ∧
    (0 < u → (equalTribes486 (perHead486 a u) (perHead486 b u) ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold equalTribes486 perHead486; exact ⟨Nat.eq_of_mul_eq_mul_right h, fun e => congrArg (fun n => n*u) e⟩

end Talmud.TribalSharesOrIndividualShares
