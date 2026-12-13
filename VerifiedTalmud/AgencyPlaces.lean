import VerifiedTalmud.Catalog

namespace Talmud.AgencyPlaces
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 6:3:1.
MODELING: Use only the four formulations for a place mismatch. Identify the unqualified tannaitic Eleazar conventionally. His dissent concerns receipt by the wife’s agent, with the other examples held fixed. -/

inductive Form where | deliver | located | accept | bring
open Form
def valid (x : Form) (same : Prop) := same ∨ x = located ∨ x = bring
def revised (p : Person) (x : Form) (same : Prop) :=
  valid x same ∨ (p = «rabbi-elazar-b-shamua» ∧ x = accept)

theorem gap (x : Form) (s : Prop) :
    (revised «rabbi-elazar-b-shamua» x s ∧ ¬valid x s) ↔ x = accept ∧ ¬s := by
  cases x <;> simp [valid,revised]
  <;> grind

theorem surviving (x : Form) :
    ¬revised «rabbi-elazar-b-shamua» x False ↔ x = deliver := by
  cases x <;> simp [valid,revised]

theorem noSimpleLocation :
    ¬∃ f : Prop → Prop, ∀ s x, f s ↔ revised «rabbi-elazar-b-shamua» x s := by
  rintro ⟨f,h⟩
  have a := h False deliver
  have b := h False accept
  simp [revised,valid] at a b
  contradiction

end Talmud.AgencyPlaces
