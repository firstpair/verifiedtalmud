import VerifiedTalmud.Catalog

namespace Talmud.ReversibleChange
open Catalog
set_option autoImplicit false

def grounds (p : Person) (g r a b : Prop) := p=«rava» ∧ ((g ∨ r) ∧ (g ∨ a) ∧ (g ∨ b))

theorem alternatives (g r a b : Prop) (x : grounds «rava» g r a b) (k : ¬g) : r ∧ a ∧ b := by
  unfold grounds at *
  grind

theorem independence (r a b : Prop) : (grounds «rava» True r a b ∧ grounds «rava» False r a b) ↔ r ∧ a ∧ b := by
  unfold grounds at *
  grind

end Talmud.ReversibleChange
