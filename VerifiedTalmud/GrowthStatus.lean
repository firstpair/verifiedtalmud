import VerifiedTalmud.Catalog

namespace Talmud.GrowthStatus
open Catalog
set_option autoImplicit false

def growth (p : Person) (r g o : Prop) := p=«rav-zera» ∧ ((r → g) ∧ (¬r → g ∧ ¬o))

theorem outsider (r g o : Prop) (x : growth «rav-zera» r g o) (q : o) : r ∧ g := by
  unfold growth at *
  grind

theorem distinguish (g o : Prop) : (growth «rav-zera» True g o ∧ growth «rav-zera» False g o) ↔ g ∧ ¬o := by
  unfold growth at *
  grind

end Talmud.GrowthStatus
