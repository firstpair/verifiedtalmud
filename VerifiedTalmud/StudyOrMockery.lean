import VerifiedTalmud.Catalog

namespace Talmud.StudyOrMockery
open Catalog

/- SOURCE: Eruvin 21b:10–11.
MODELING: Rava reads study rather than mockery. Compare logical force of two proposed readings without assuming study and mockery exhaustive. -/

def study (p : Person) (studies : Prop) (delight : Prop) := p=rava ∧ (studies → delight)

def mockery (mocks : Prop) (sanction : Prop) := mocks → sanction

theorem differentForce (studies : Prop) (mocks : Prop) (delight : Prop) (sanction : Prop) : studies → ¬mocks → (mockery mocks sanction ∧ ¬study rava studies delight ↔ ¬delight) := by
  unfold study mockery at *
  grind

theorem reverseSeparation (studies : Prop) (mocks : Prop) (delight : Prop) (sanction : Prop) : mocks → ¬studies → (study rava studies delight ∧ ¬mockery mocks sanction ↔ ¬sanction) := by
  unfold study mockery at *
  grind

end Talmud.StudyOrMockery
