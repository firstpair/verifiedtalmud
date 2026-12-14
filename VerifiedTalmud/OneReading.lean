import VerifiedTalmud.Catalog

namespace Talmud.OneReading
open Catalog

/- SOURCE: Sanhedrin 62b:14–15.
MODELING: Use two possible readings A and B of a two-clause source. Formalize Yohanan’s preference as a demand for one reading fitting both. -/

def common (p : Person) (firstA : Prop) (firstB : Prop) (lastA : Prop) (lastB : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((firstA ∧ lastA) ∨ (firstB ∧ lastB))

def separate (firstA : Prop) (firstB : Prop) (lastA : Prop) (lastB : Prop) := (firstA ∨ firstB) ∧ (lastA ∨ lastB)

theorem failurePattern (firstA : Prop) (firstB : Prop) (lastA : Prop) (lastB : Prop) : separate firstA firstB lastA lastB ∧ ¬common «rabbi-yochanan-b-napacha» firstA firstB lastA lastB ↔ (firstA ∧ ¬firstB ∧ ¬lastA ∧ lastB) ∨ (¬firstA ∧ firstB ∧ lastA ∧ ¬lastB) := by
  unfold common separate at *
  grind

theorem flexibleFirstClause (firstA : Prop) (firstB : Prop) (lastA : Prop) (lastB : Prop) : firstA → firstB → (common «rabbi-yochanan-b-napacha» firstA firstB lastA lastB ↔ separate firstA firstB lastA lastB) := by
  unfold common separate at *
  grind

end Talmud.OneReading
