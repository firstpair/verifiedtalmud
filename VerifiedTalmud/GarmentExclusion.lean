import VerifiedTalmud.Catalog

namespace Talmud.GarmentExclusion
open Catalog

/- SOURCE: Yoma 73a:3–5.
MODELING: Test Abaye’s explanation for a bar on service in either outfit. Assume only the two stated barriers in this model. The later consultation question is distinct. -/

def blocked (p : Person) (high rivalry demotion : Prop) :=
  p = abaye ∧ ((high ∧ rivalry) ∨ (¬ high ∧ demotion))

theorem both (r d : Prop) :
    (∀ high : Prop, blocked abaye high r d) ↔ r ∧ d := by
  constructor
  · intro h
    have a := h True
    have b := h False
    simp [blocked] at a b
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩ high
    simp [blocked,a,b]
    exact Classical.em _

theorem missing (d : Prop) :
    ¬ blocked abaye True False d ∧ ¬ ∀ high : Prop, blocked abaye high False d := by
  rw [both]
  simp [blocked]

theorem asymmetric (r d : Prop) :
    ¬ (blocked abaye True r d ↔ blocked abaye False r d) ↔ ¬ (r ↔ d) := by
  simp [blocked]

end Talmud.GarmentExclusion
