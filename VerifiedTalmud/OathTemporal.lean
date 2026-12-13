import VerifiedTalmud.Catalog

namespace Talmud.OathTemporal
open Catalog

/- SOURCE: Shevuot 26a:6–13.
MODELING: Restrict to otherwise eligible discretionary oaths. Compare the temporal scope of the two methods and the rejected reversal based on good or harm. Exclude coincident times from past versus future. -/

def applies (student teacher : Person) (oath act : Nat) :=
  (student = Person.akiva ∧ teacher = «nahum-of-gamzo») ∨
  (student = «rabbi-yishmael-b-elisha» ∧ teacher = «rabbi-nehunya-b-hakanah» ∧ oath < act)

theorem contrast (o a : Nat) (h : o ≠ a) :
    (applies Person.akiva «nahum-of-gamzo» o a ∧
      ¬ applies «rabbi-yishmael-b-elisha» «rabbi-nehunya-b-hakanah» o a) ↔ a < o := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  simp [applies,ne]
  <;> omega

theorem reversed (o a : Nat) (goodOrHarm : Prop) :
    ¬ (applies «rabbi-yishmael-b-elisha» «rabbi-nehunya-b-hakanah» o a ↔ goodOrHarm) ↔
    (o < a ∧ ¬ goodOrHarm) ∨ (a ≤ o ∧ goodOrHarm) := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  simp [applies,ne]
  <;> grind

end Talmud.OathTemporal
