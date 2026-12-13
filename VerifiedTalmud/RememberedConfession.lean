import VerifiedTalmud.Catalog

namespace Talmud.RememberedConfession
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:7:7.
MODELING: Compare what triggers the proverb’s censure, distinguishing repetition of a confession from repeating the sin. Memory alone need not be verbal. -/

def censure (p : Person) (again : Prop) := p=Person.eliezer ∧ again

def others (confess : Prop) := confess

theorem jointRestraint (confess : Prop) (again : Prop) (remember : Prop) : remember → (¬others confess ∧ ¬censure Person.eliezer again ↔ ¬again ∧ ¬confess) := by
  unfold censure others at *
  grind

theorem oppositeJudgments (confess : Prop) (again : Prop) : ¬(others confess ↔ censure Person.eliezer again) ↔ (again ∧ ¬confess) ∨ (confess ∧ ¬again) := by
  unfold censure others at *
  grind

end Talmud.RememberedConfession
