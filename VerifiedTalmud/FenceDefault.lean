import VerifiedTalmud.Catalog

namespace Talmud.FenceDefault
open Catalog
set_option autoImplicit false

def fence (p : Person) (g c n : Prop) := p=«rava» ∧ (c ∨ (g ∧ ¬n))

theorem defaults (c n : Prop) : (fence «rava» True c n ∧ ¬fence «rava» False c n) ↔ ¬c ∧ ¬n := by
  unfold fence at *
  grind

theorem inversion (g : Prop) (x : fence «rava» g False False) : ¬fence «rava» (¬g) False False ∧ fence «rava» (¬g) True False := by
  unfold fence at *
  grind

end Talmud.FenceDefault
