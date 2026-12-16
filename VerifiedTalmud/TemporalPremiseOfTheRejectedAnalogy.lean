import VerifiedTalmud.Catalog
/-! 77b:1. Continue the answer from 77a. Compare a delayed onset with a contemporaneous one, abstracting from all physical circumstances. Given immediate onset in the second case, agreement on this criterion alone forces immediate onset in the first. This establishes no independent verdict. -/
namespace Talmud.TemporalPremiseOfTheRejectedAnalogy
open Catalog

def words : List String := ["בשעתיה", "הכא", "בלא", "שרגא", "נמי", "מתחיל", "הבלא", "בשעתיה:"]

abbrev immediate229 (act onset : Nat) := act = onset
abbrev parallel229 (act first second : Nat) := immediate229 act first ↔ immediate229 act second

theorem textualCase (a x y : Nat) :
    ((words.drop 5).take 3 = ["מתחיל", "הבלא", "בשעתיה:"]) ∧
    (a < x → y = a → ¬ parallel229 a x y) := by
  refine ⟨by decide, ?_⟩
  unfold parallel229 immediate229
  omega

theorem consequence (a x : Nat) :
    ((words.drop 0).take 1 = ["בשעתיה"] ∧
     (words.drop 5).take 3 = ["מתחיל", "הבלא", "בשעתיה:"]) ∧
    (parallel229 a x a ↔ x = a) := by
  refine ⟨by decide, ?_⟩
  unfold parallel229 immediate229
  omega

end Talmud.TemporalPremiseOfTheRejectedAnalogy
