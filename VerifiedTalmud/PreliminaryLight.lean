import VerifiedTalmud.Catalog

namespace Talmud.PreliminaryLight
open Catalog

/- SOURCE: Pesachim 2a:1–3.
MODELING: Model the initial literal reading of Huna and Yehuda concerning or. The morning verse can describe illumination rather than define the noun. No conclusion about the final timing. -/

def preliminaryLight (p : Person) (night : Prop) (day : Prop) :=
 (p=«rav-huna» ∧ (day)) ∨ (p=«rav-yehudah-b-yechezkel» ∧ (night))

theorem contrast (night : Prop) (day : Prop) : ¬(preliminaryLight «rav-huna» night day ↔ preliminaryLight «rav-yehudah-b-yechezkel» night day) ↔ (day ∧ ¬night) ∨ (night ∧ ¬day) := by
  have ne : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold preliminaryLight; grind

theorem intersection (night : Prop) (day : Prop) : ¬preliminaryLight «rav-huna» night day ∧ ¬preliminaryLight «rav-yehudah-b-yechezkel» night day ↔ ¬day ∧ ¬night := by
  have ne : «rav-huna» ≠ «rav-yehudah-b-yechezkel» := by decide
  unfold preliminaryLight; grind

end Talmud.PreliminaryLight
