import VerifiedTalmud.Catalog

namespace Talmud.SiblingSplit
open Catalog
set_option autoImplicit false

def share (p : Person) (d c j : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((d → c) ∧ (¬d → j) ∧ (j ↔ c))

theorem both (d c j : Prop) (x : share «rabbi-elazar-b-pedat» d c j) : c ∧ j := by
  unfold share at *
  grind

theorem limit (d c j : Prop) (x : d) (y : d → c) (z : ¬j) : (d → c) ∧ ¬share «rabbi-elazar-b-pedat» d c j := by
  unfold share at *
  grind

end Talmud.SiblingSplit
