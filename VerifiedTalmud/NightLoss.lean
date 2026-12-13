import VerifiedTalmud.Catalog

namespace Talmud.NightLoss
open Catalog
set_option autoImplicit false

def loss (p : Person) (r d a l : Prop) := p=«rava» ∧ ((l ↔ d ∧ (r ∨ a)))

theorem explanations (d a : Prop) : (loss «rava» True d a True ∧ loss «rava» False d a False) ↔ d ∧ ¬a := by
  unfold loss at *
  grind

theorem night (r a : Prop) : loss «rava» r False a False ∧ ¬loss «rava» r False a True := by
  unfold loss at *
  grind

end Talmud.NightLoss
