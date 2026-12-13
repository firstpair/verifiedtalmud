import VerifiedTalmud.Catalog

namespace Talmud.AudibleRecital
open Catalog
set_option autoImplicit false

def hearing (p : Person) (g s h : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((g ∨ s) ∧ ¬h)

theorem other (s h : Prop) : (hearing «rabbi-yose-b-chalafta» True s h ∧ ¬ hearing «rabbi-yose-b-chalafta» False s h) ↔ ¬s ∧ ¬h := by
  unfold hearing at *
  grind

theorem underdetermined (h : Prop) : (hearing «rabbi-yose-b-chalafta» True True h ↔ hearing «rabbi-yose-b-chalafta» False True h) ∧ (¬ hearing «rabbi-yose-b-chalafta» True False h ↔ h) := by
  unfold hearing at *
  grind

end Talmud.AudibleRecital
