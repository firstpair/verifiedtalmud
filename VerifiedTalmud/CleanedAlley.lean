import VerifiedTalmud.Catalog

namespace Talmud.CleanedAlley
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 1:1:3.
MODELING: Use Hillel's conceded clean case and Shammai's analogical classification, isolating the scope of retrospective impurity. -/

def concession (p : Person) (cleaned : Prop) (retroactive : Prop) := p=Person.hillel ∧ (cleaned → ¬retroactive)

def analogy (p : Person) (cleaned : Prop) (analogous : Prop) := p=Person.shammai ∧ (analogous → cleaned)

theorem transfer (cleaned : Prop) (retroactive : Prop) (analogous : Prop) : concession Person.hillel cleaned retroactive → analogy Person.shammai cleaned analogous → analogous → ¬retroactive := by
  unfold concession analogy at *
  grind

theorem separatingTheObjection (cleaned : Prop) (retroactive : Prop) (analogous : Prop) : retroactive → (concession Person.hillel cleaned retroactive ∧ analogy Person.shammai cleaned analogous ↔ ¬cleaned ∧ ¬analogous) := by
  unfold concession analogy at *
  grind

end Talmud.CleanedAlley
