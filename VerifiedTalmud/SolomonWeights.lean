import VerifiedTalmud.Catalog

namespace Talmud.SolomonWeights
open Catalog
set_option autoImplicit false

def readings (p : Person) (s h e y : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((s ↔ h) ∧ (h ↔ e) ∧ ¬(e ↔ y))

theorem isolate (s h e y : Prop) (x : readings «rabbi-yose-b-chalafta» s h e y) : (s ↔ ¬y) ∧ (h ↔ ¬y) := by
  unfold readings at *
  grind

theorem limit (s h e y : Prop) (x : readings «rabbi-yose-b-chalafta» s h e y) : readings «rabbi-yose-b-chalafta» (¬s) (¬h) (¬e) (¬y) ∧ ¬readings «rabbi-yose-b-chalafta» s h e (¬y) := by
  unfold readings at *
  grind

end Talmud.SolomonWeights
