import VerifiedTalmud.Catalog

namespace Talmud.OpenCourtyards
open Catalog
set_option autoImplicit false

def courtyard (p : Person) (e c t : Prop) := p=«rabbi-nehemiyah» ∧ (e → t) ∨ p=«rabbi-yose-b-chalafta» ∧ (¬c → ¬t)

theorem conflict (e c : Prop) : (¬∃ t : Prop, courtyard «rabbi-nehemiyah» e c t ∧ courtyard «rabbi-yose-b-chalafta» e c t) ↔ e ∧ ¬c := by
  have d : «rabbi-nehemiyah» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold courtyard
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact h ⟨e,by grind⟩
  · grind

theorem undecided (e c : Prop) : (courtyard «rabbi-nehemiyah» e c False ∧ courtyard «rabbi-yose-b-chalafta» e c True) ↔ ¬e ∧ c := by
  have distinct : «rabbi-nehemiyah» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold courtyard at *
  grind

end Talmud.OpenCourtyards
