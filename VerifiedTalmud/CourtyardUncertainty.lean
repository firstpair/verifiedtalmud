import VerifiedTalmud.Catalog

namespace Talmud.CourtyardUncertainty
open Catalog
set_option autoImplicit false

def clean (p : Person) (u h : Prop) := p=«rav-ashi» ∧ (u ∨ ¬h)

theorem test (h : Prop) : clean «rav-ashi» True h ∧ ¬clean «rav-ashi» False h ↔ h := by
  unfold clean at *
  grind

theorem weak (u : Prop) : clean «rav-ashi» u False ∧ (clean «rav-ashi» u True ↔ u) := by
  unfold clean at *
  grind

end Talmud.CourtyardUncertainty
