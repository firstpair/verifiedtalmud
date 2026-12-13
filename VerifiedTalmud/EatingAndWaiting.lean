import VerifiedTalmud.Catalog
/-! 7:5:4. The example answered to Yonah distinguishes immediate permission for teruma from the separate three-month wait. -/
namespace Talmud.EatingAndWaiting
open Catalog

def elapsed (p : Person) (food : Bool) (months : Nat) : Prop :=
  p = «rabbi-yonah» ∧ (food = true ∨ 3 ≤ months)
theorem divergence (m : Nat) : (elapsed «rabbi-yonah» true m ∧ ¬ elapsed «rabbi-yonah» false m) ↔ m < 3 := by
  simp [elapsed]
theorem convergence (m : Nat) : (elapsed «rabbi-yonah» true m ↔ elapsed «rabbi-yonah» false m) ↔ 3 ≤ m := by
  simp [elapsed]

end Talmud.EatingAndWaiting
