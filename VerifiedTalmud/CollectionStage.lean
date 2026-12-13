import VerifiedTalmud.Catalog

namespace Talmud.CollectionStage
open Catalog
set_option autoImplicit false

def sale (p : Person) (c : Prop) (d r : Nat) := p=«rav-pappa» ∧ (c ∧ r<d)

theorem shortage (c : Prop) (d r k : Nat) (x : sale «rav-pappa» c d r) : (¬ sale «rav-pappa» c d (r+k) ↔ d-r≤k) := by
  unfold sale at *
  grind

theorem timing (d r : Nat) : (sale «rav-pappa» True d r ∧ ¬ sale «rav-pappa» False d r) ↔ r<d := by
  unfold sale at *
  grind

end Talmud.CollectionStage
