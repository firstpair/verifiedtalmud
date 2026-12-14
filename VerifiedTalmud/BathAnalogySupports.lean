import VerifiedTalmud.Catalog

namespace Talmud.BathAnalogySupports
open Catalog
set_option autoImplicit false

def supports (p : Person) (w i : Prop) := p=«rabbi-akiva» ∧ (w ∨ i)

theorem residual (w i : Prop) (h : supports «rabbi-akiva» w i) (k : ¬w) : i ∧ supports «rabbi-akiva» False i := by
  unfold supports at *
  grind

theorem difference (w i : Prop) : (supports «rabbi-akiva» w i ∧ ¬supports «rabbi-akiva» w False) ↔ i ∧ ¬w := by
  unfold supports at *
  grind

end Talmud.BathAnalogySupports
