import VerifiedTalmud.Catalog

namespace Talmud.KinshipTeaching
open Catalog
set_option autoImplicit false

def learn (p : Person) (g a q : Prop) := p=«rav-chisda» ∧ ((g → a) ∧ (¬g → q))

theorem routes (g a q : Prop) (x : learn «rav-chisda» g a q) : a ∨ q := by
  unfold learn at *
  grind

theorem inference (q : Prop) : (learn «rav-chisda» True True q ∧ learn «rav-chisda» False True q) ↔ q := by
  unfold learn at *
  grind

end Talmud.KinshipTeaching
