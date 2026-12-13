import VerifiedTalmud.Catalog

namespace Talmud.AbsenceVow
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 9:1:1.
MODELING: Compare the drinking responses while still subject to the master. Once freed require completion separately. -/

def meir (p : Person) (absent : Prop) (drink : Prop) (free : Prop) (completed : Prop) := p=«rabbi-meir» ∧ (absent ∧ ¬free → ¬drink) ∧ (free → completed)

def yose (p : Person) (absent : Prop) (drink : Prop) (free : Prop) (completed : Prop) := p=«rabbi-yose-b-chalafta» ∧ (absent ∧ ¬free → drink) ∧ (free → completed)

theorem conflictingAnswers (absent : Prop) (drink : Prop) (free : Prop) (completed : Prop) : (free → completed) → (¬(meir «rabbi-meir» absent drink free completed ∧ yose «rabbi-yose-b-chalafta» absent drink free completed) ↔ absent ∧ ¬free) := by
  unfold meir yose at *
  grind

theorem oneViableResponse (absent : Prop) (drink : Prop) (free : Prop) (completed : Prop) : meir «rabbi-meir» absent drink free completed ∨ yose «rabbi-yose-b-chalafta» absent drink free completed ↔ (free → completed) := by
  unfold meir yose at *
  grind

end Talmud.AbsenceVow
