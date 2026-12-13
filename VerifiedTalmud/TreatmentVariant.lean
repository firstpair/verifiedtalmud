import VerifiedTalmud.Catalog

namespace Talmud.TreatmentVariant
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:1:10.
MODELING: Two transmitted readings of Eliezer. Model only makeup and treatments, allowing a preparation to serve both purposes. -/

def covers (speaker : Person) (wide makeup care : Prop) :=
  speaker = Person.eliezer ∧ (makeup ∨ wide ∧ care)

theorem separates (m c : Prop) :
    (covers Person.eliezer True m c ∧ ¬ covers Person.eliezer False m c) ↔
    c ∧ ¬ m := by
  simp [covers]
  <;> grind

theorem indistinguishable (m c : Nat → Prop) :
    (∀ i, covers Person.eliezer True (m i) (c i) ↔
      covers Person.eliezer False (m i) (c i)) ↔ ∀ i, c i → m i := by
  simp [covers]
  <;> grind

end Talmud.TreatmentVariant
