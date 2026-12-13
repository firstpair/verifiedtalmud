import VerifiedTalmud.Catalog

namespace Talmud.BasketOrder
open Catalog
set_option autoImplicit false

def labels (p : Person) (a b : Nat) (x y : Prop) := p=«rabbi-meir» ∧ ((x ↔ a≤b) ∧ (y ↔ b≤a))

theorem simultaneous (a b : Nat) (x y : Prop) (h : labels «rabbi-meir» a b x y) : (x ∧ y ↔ a=b) ∧ (x ∨ y) := by
  unfold labels at *
  grind

theorem reversal (a b : Nat) (x y : Prop) (h : labels «rabbi-meir» a b x y) : labels «rabbi-meir» b a y x ∧ (labels «rabbi-meir» b a x y ↔ a=b) := by
  unfold labels at *
  grind

end Talmud.BasketOrder
