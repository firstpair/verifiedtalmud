import VerifiedTalmud.Catalog

namespace Talmud.GenerationLengths
open Catalog

/- SOURCE: Sanhedrin 99a:2–3.
MODELING: Conditional comparison of the forty- and seventy-year readings with Rabbi’s three generations. Equal duration in whole years is an added hypothesis. No prediction or fixed generation length. -/

def duration (p : Person) (years generation : Nat) :=
 (p=Person.eliezer ∧ years=40) ∨ (p=«rabbi-elazar-b-azaryah» ∧ years=70) ∨
 (p=rabi ∧ years=3*generation)

theorem neither (y g : Nat) (h : duration Person.eliezer y g ∨ duration «rabbi-elazar-b-azaryah» y g) : ¬duration rabi y g := by
  have a : Person.eliezer ≠ rabi := by decide
  have b : «rabbi-elazar-b-azaryah» ≠ rabi := by decide
  unfold duration at *; grind

theorem between (y g : Nat) (h : duration rabi y g) : (40<y ∧ y<70) ↔ (14≤g ∧ g≤23) := by
  have a : Person.eliezer ≠ rabi := by decide
  have b : «rabbi-elazar-b-azaryah» ≠ rabi := by decide
  unfold duration at *; grind

end Talmud.GenerationLengths
