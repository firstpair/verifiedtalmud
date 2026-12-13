import VerifiedTalmud.Catalog

namespace Talmud.ExceptionReversal
open Catalog

/- SOURCE: Gittin 82b:15–16.
MODELING: Abaye leaves open whether the second formula adds the excluded pair or replaces the original permissions. Group the named pair together. -/

def exceptionReversal (p : Person) (pair : Prop) (other : Prop) (additive : Prop) := p=abaye ∧ (pair ∨ (other ∧ additive))

theorem criterion (pair : Prop) (other : Prop) : exceptionReversal abaye pair other True ∧ ¬exceptionReversal abaye pair other False ↔ other ∧ ¬pair := by
  unfold exceptionReversal at *
  grind

theorem consequence (pair : Prop) (other : Prop) : exceptionReversal abaye pair other True ∧ exceptionReversal abaye pair other False ↔ pair := by
  unfold exceptionReversal at *
  grind

end Talmud.ExceptionReversal
