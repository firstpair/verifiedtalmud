import VerifiedTalmud.Catalog

namespace Talmud.StudyLevels
open Catalog
set_option autoImplicit false

def review (p : Person) (f e : Prop) := p=«rabbi-yose-b-chalafta» ∧ (f ∧ ¬e)

theorem restrict (f e : Prop) (x : review «rabbi-yose-b-chalafta» f e) : ¬review «rabbi-yose-b-chalafta» f True ∧ ¬review «rabbi-yose-b-chalafta» False e ∧ ¬(f → e) := by
  unfold review at *
  grind

theorem contrast (f : Prop) : (review «rabbi-yose-b-chalafta» f False ∧ ¬review «rabbi-yose-b-chalafta» f True) ↔ f := by
  unfold review at *
  grind

end Talmud.StudyLevels
