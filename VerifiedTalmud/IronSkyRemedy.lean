import VerifiedTalmud.Catalog

namespace Talmud.IronSkyRemedy
open Catalog
set_option autoImplicit false

def reading (p : Person) (d c r : Prop) := p=«rabbi-ammi» ∧ ((d → c) ∧ (c ∧ d → r))

theorem response (d c r : Prop) (x : reading «rabbi-ammi» d c r) (h : d) : c ∧ r := by
  unfold reading at *
  grind

theorem limit (c r : Prop) : (reading «rabbi-ammi» False c r ∧ ¬ reading «rabbi-ammi» True c r) ↔ ¬c ∨ ¬r := by
  unfold reading at *
  grind

end Talmud.IronSkyRemedy
