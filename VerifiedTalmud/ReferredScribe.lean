import VerifiedTalmud.Catalog

namespace Talmud.ReferredScribe
open Catalog
set_option autoImplicit false

def assessment (p : Person) (v a h : Prop) := p=«rav» ∧ v ∧ (h → ¬a)

theorem inference (v a h : Prop) (x : assessment «rav» v a h) (j : h) : ¬(v → a) ∧ (a → v) := by
  unfold assessment at *
  grind

theorem policy (v h : Prop) : assessment «rav» v True h ∧ assessment «rav» v False h ↔ v ∧ ¬h := by
  unfold assessment at *
  grind

end Talmud.ReferredScribe
