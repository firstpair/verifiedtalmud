import VerifiedTalmud.Catalog

namespace Talmud.LossAndWithdrawal
open Catalog
set_option autoImplicit false

def advantage (p : Person) (l f a : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((a ↔ ¬l ∨ f))

theorem distinguish (l x y : Prop) (h : advantage «rav-nahman-b-yitzhak» l False x) (k : advantage «rav-nahman-b-yitzhak» l True y) : (x≠y ↔ l) ∧ y := by
  unfold advantage at *
  grind

theorem denial (l f a : Prop) (x : advantage «rav-nahman-b-yitzhak» l f a) : (¬a ↔ l ∧ ¬f) := by
  unfold advantage at *
  grind

end Talmud.LossAndWithdrawal
