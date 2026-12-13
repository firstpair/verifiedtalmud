import VerifiedTalmud.Catalog

namespace Talmud.DayNineteen
open Catalog

/- SOURCE: Niddah 54a:4–6.
MODELING: Ashi retains the requirement from day ten even though day eleven creates none. Assume day eleven is clean exactly when there is no discharge then. Track the earliest day available for observation, counting from cycle day seventeen. -/

def dayNineteen (p : Person) (tenth : Prop) (eleventh : Prop) (observation : Nat) := p=«rav-ashi» ∧ (tenth ∧ (eleventh → observation=19) ∧ (¬eleventh → observation=18))

theorem criterion (tenth : Prop) (eleventh : Prop) : dayNineteen «rav-ashi» tenth eleventh 19 ↔ tenth ∧ eleventh := by
  unfold dayNineteen at *
  grind

theorem consequence (tenth : Prop) (eleventh : Prop) (observation : Nat) (h : dayNineteen «rav-ashi» tenth eleventh observation) : 18≤observation ∧ observation≤19 := by
  unfold dayNineteen at *
  by_cases hEleven : eleventh <;> grind

end Talmud.DayNineteen
