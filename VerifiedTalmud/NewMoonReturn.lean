import VerifiedTalmud.Catalog
/-! 29b:2. The initial report before the qualification about stepping back. Ordered stages 0 service, 1 thanksgiving, 2 peace, 3 finished. -/
namespace Talmud.NewMoonReturn
open Catalog

def returnStage (p : Person) (stage : Nat) (restart : Prop) :=
  p = «rabbi-yehoshua-b-levi» ∧ stage ≤ 3 ∧ (restart ↔ stage = 3)

theorem withinPrayer (s : Nat) (r : Prop) (h : returnStage «rabbi-yehoshua-b-levi» s r) : ¬ r ↔ s ≤ 2 := by
  unfold returnStage at h
  grind

theorem later (a b : Nat) (r : Prop) (h : returnStage «rabbi-yehoshua-b-levi» a True) (k : returnStage «rabbi-yehoshua-b-levi» b r)
    (e : a ≤ b) : r := by
  simp [returnStage] at h k
  grind

end Talmud.NewMoonReturn
