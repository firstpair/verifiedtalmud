import VerifiedTalmud.Catalog

namespace Talmud.BrokenGood
open Catalog
set_option autoImplicit false

def fear (p : Person) (g b c : Prop) := p=«rav-ashi» ∧ (g ∧ b → c)

theorem omission (g b c : Prop) (h : fear «rav-ashi» g b c) (x : b) (y : ¬c) : ¬g := by
  unfold fear at *
  grind

theorem boundary : fear «rav-ashi» True False False ∧ fear «rav-ashi» False True False := by
  unfold fear at *
  grind

end Talmud.BrokenGood
