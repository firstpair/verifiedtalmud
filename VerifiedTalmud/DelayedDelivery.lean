import VerifiedTalmud.Catalog

namespace Talmud.DelayedDelivery
open Catalog
set_option autoImplicit false

def delivery (p : Person) (u : Prop) (w g : Nat) := p=«rabbi-yose-b-chalafta» ∧ (w≤g ∧ 12≤g ∧ (u ∨ 12≤w))

theorem gap (w g : Nat) : (delivery «rabbi-yose-b-chalafta» True w g ∧ ¬ delivery «rabbi-yose-b-chalafta» False w g) ↔ w<12 ∧ 12≤g := by
  unfold delivery at *
  grind

theorem late (w g : Nat) (h : 12≤w) : (delivery «rabbi-yose-b-chalafta» True w g ↔ delivery «rabbi-yose-b-chalafta» False w g) ∧ (delivery «rabbi-yose-b-chalafta» False w g ↔ w≤g) := by
  unfold delivery at *
  grind

end Talmud.DelayedDelivery
