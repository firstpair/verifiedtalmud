import VerifiedTalmud.Catalog

namespace Talmud.CycleConcession
open Catalog
set_option autoImplicit false

def backward (p : Person) (f s : Prop) := p=«rabbi-dosa» ∧ (¬f ∨ ¬s)

theorem gap (f s : Prop) : (backward «rabbi-dosa» f False ∧ ¬ backward «rabbi-dosa» f s) ↔ f ∧ s := by
  unfold backward at *
  grind

theorem offTime (f : Prop) : (backward «rabbi-dosa» f False ↔ backward «rabbi-dosa» f True) ↔ ¬f := by
  unfold backward at *
  grind

end Talmud.CycleConcession
