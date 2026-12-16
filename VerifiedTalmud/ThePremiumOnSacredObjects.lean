import VerifiedTalmud.Catalog
/-! 45b:1. The clause on 45a concerns scrolls, phylacteries and mezuzot. The stated public benefit is avoiding an incentive to steal them for resale. Use a discrete unit of account. The numerical test identifies the excess and makes no prediction about actual theft rates. -/
namespace Talmud.ThePremiumOnSacredObjects
open Catalog

def words : List String := ["מפני", "תיקון", "העולם:"]

abbrev premium611 (value request : Nat) := request - value

theorem textualCase (v p : Nat) :
    ((words.drop 0).take 3 = ["מפני", "תיקון", "העולם:"]) ∧
    (premium611 v p = 0 ↔ p ≤ v) := by
  refine ⟨by decide, ?_⟩
  unfold premium611
  omega

theorem consequence (v : Nat) :
    ((words.drop 0).take 3 = ["מפני", "תיקון", "העולם:"]) ∧
    (premium611 v (v+1) = 1) := by
  refine ⟨by decide, ?_⟩
  unfold premium611
  omega

end Talmud.ThePremiumOnSacredObjects
