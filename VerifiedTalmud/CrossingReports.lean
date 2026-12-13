import VerifiedTalmud.Catalog

namespace Talmud.CrossingReports
open Catalog

/- SOURCE: Yoma 77b:7–8.
MODELING: Represent the two accounts of the visit by the direction of travel. A student going to a teacher is already covered. A teacher going to a student would supply evidence for the new case. No permission is inferred from the contested report. -/

def visit (reversed : Prop) (traveler host : Person) :=
  (¬reversed ∧ traveler=«zeiri» ∧ host=«rav-chiya-b-ashi») ∨
  (reversed ∧ traveler=«rav-chiya-b-ashi» ∧ host=«zeiri»)

theorem direction (r : Prop) : (visit r «zeiri» «rav-chiya-b-ashi» ↔ ¬r) ∧ (visit r «rav-chiya-b-ashi» «zeiri» ↔ r) := by
  have h : «zeiri» ≠ «rav-chiya-b-ashi» := by decide
  unfold visit; grind

theorem noCommon : ¬∃ a b c, visit True a b ∧ visit False a c := by
  have h : «zeiri» ≠ «rav-chiya-b-ashi» := by decide
  unfold visit; grind

end Talmud.CrossingReports
