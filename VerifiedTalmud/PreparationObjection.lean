import VerifiedTalmud.Catalog

namespace Talmud.PreparationObjection
open Catalog

/- SOURCE: Eruvin 38a:12–13.
MODELING: Test the Sages' inference from inability to make the eruv to one sanctity. Eliezer supplies an independent preparation obstacle. Either obstacle suffices in this two-cause model. -/

def explain (p : Person) (united : Prop) (preparation : Prop) (blocked : Prop) := p=Person.eliezer ∧ (blocked ↔ united ∨ preparation)

theorem whenTheInferenceWorks (united : Prop) (preparation : Prop) (blocked : Prop) : explain Person.eliezer united preparation blocked → (¬(blocked → united) ↔ preparation ∧ ¬united) := by
  unfold explain at *
  grind

theorem independenceOfSanctity (preparation : Prop) : preparation → explain Person.eliezer True preparation True ∧ explain Person.eliezer False preparation True := by
  unfold explain at *
  grind

end Talmud.PreparationObjection
