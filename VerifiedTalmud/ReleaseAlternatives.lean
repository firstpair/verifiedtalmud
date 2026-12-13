import VerifiedTalmud.Catalog

namespace Talmud.ReleaseAlternatives
open Catalog

/- SOURCE: Gittin 38a:13–16.
MODELING: Model the two explanations offered for the request sent to Abba bar Zutra. He is the addressee, not the author of either answer. The variables record initial feasibility, community participation and a change making release feasible. They do not make predictions about people. -/

def rationale (recipient : Person) (possible joint revised : Prop) :=
  recipient = «rabbi-abba-b-zutra» ∧
    ((possible ∧ joint) ∨ (¬possible ∧ revised))

theorem bothCases (j r : Prop) :
    (∀ p, rationale «rabbi-abba-b-zutra» p j r) ↔ j ∧ r := by
  constructor
  · intro h
    have a := h True
    have b := h False
    unfold rationale at *
    grind
  · unfold rationale
    grind

theorem undecided :
    ¬∃ f : Prop → Prop, ∀ p j r, f (rationale «rabbi-abba-b-zutra» p j r) ↔ p := by
  rintro ⟨f,h⟩
  have a := h True True False
  have b := h False False True
  simp [rationale] at a b
  contradiction

theorem elimination (p j r : Prop)
    (h : rationale «rabbi-abba-b-zutra» p j r) (exclusive : ¬(j ∧ r)) :
    (p ↔ j) ∧ (¬p ↔ r) := by
  unfold rationale at h
  grind

end Talmud.ReleaseAlternatives
