import VerifiedTalmud.Catalog

namespace Talmud.ChildDependence
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:9:1–2.
MODELING: Compare two descriptions of dependency for the sukkah obligation only. The hygiene criterion belongs to the house of Yannai. Do not identify it as Yannai’s personal opinion or infer an eruv rule from this test. -/

def required (p : Person) (calls : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ ¬ calls

theorem distinguishing (calls help : Prop) :
    ¬ (required «rabbi-yochanan-b-napacha» calls ↔ ¬ help) ↔
      (calls ∧ ¬ help) ∨ (help ∧ ¬ calls) := by
  simp [required]
  <;> grind

theorem inclusion (calls help : Nat → Prop) :
    (∀ i, required «rabbi-yochanan-b-napacha» (calls i) → ¬ help i) ↔
      ∀ i, help i → calls i := by
  simp [required]
  <;> grind

theorem commonCases (calls help : Nat → Prop) :
    (∀ i, required «rabbi-yochanan-b-napacha» (calls i) ↔ ¬ help i) ↔
      ∀ i, calls i ↔ help i := by
  simp [required]
  constructor <;> intro h i <;> specialize h i <;> grind

end Talmud.ChildDependence
