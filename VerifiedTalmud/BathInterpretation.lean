import VerifiedTalmud.Catalog

namespace Talmud.BathInterpretation
open Catalog
set_option autoImplicit false

def reading (p : Person) (v c h : Prop) := p=«rabbi-shimon-b-menasya» ∧ (v ∧ c ∨ ¬v ∧ h)

theorem test (c h : Prop) : (reading «rabbi-shimon-b-menasya» True c h ∧ ¬ reading «rabbi-shimon-b-menasya» False c h) ↔ c ∧ ¬h := by
  unfold reading at *
  grind

theorem distinguish (c h : Prop) : (reading «rabbi-shimon-b-menasya» True c h ↔ reading «rabbi-shimon-b-menasya» False c h) ↔ (c ↔ h) := by
  unfold reading at *
  grind

end Talmud.BathInterpretation
