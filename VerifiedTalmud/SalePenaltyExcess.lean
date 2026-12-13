import VerifiedTalmud.Catalog
/-! 89b:14–15. INFERENCE Rava’s reading of the penalty on a purported sale of a burnt offering or peace offering. Compare full receipt with a value cap. -/
namespace Talmud.SalePenaltyExcess
open Catalog

def assigned (p : Person) (v paid : Nat) := if p = «rava» then paid else min v paid

theorem surplus (v x : Nat) (h : v ≤ x) :
    assigned «rava» v x = v + (x-v) := by simp [assigned]; omega

theorem exceedsCap (v x : Nat) :
    min v x < assigned «rava» v x ↔ v < x := by simp [assigned]; omega

theorem fiveForFour : assigned «rava» 4 5 - min 4 5 = 1 ∧ assigned «rava» 4 5 = 5 := by decide

end Talmud.SalePenaltyExcess
