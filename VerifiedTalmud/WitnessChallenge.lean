import VerifiedTalmud.Catalog

namespace Talmud.WitnessChallenge
open Catalog

/- SOURCE: Sanhedrin 32b:11–12.
MODELING: Compare Ulla’s concern and Yehuda’s willingness to accept silence. Distinguish predicted effect from a further procedural bar. -/

def objection (p : Person) (challenged : Prop) (silent : Prop) := p=«ulla» ∧ (challenged → silent)

def proposal (p : Person) (challenged : Prop) (admissible : Prop) := p=«rav-yehudah-b-yechezkel» ∧ challenged ∧ admissible

theorem incompatibilityPremise (challenged : Prop) (silent : Prop) (admissible : Prop) : objection «ulla» challenged silent → proposal «rav-yehudah-b-yechezkel» challenged admissible → ¬(silent → ¬admissible) := by
  unfold objection proposal at *
  grind

theorem independentPrediction (challenged : Prop) (silent : Prop) : objection «ulla» challenged silent → challenged → proposal «rav-yehudah-b-yechezkel» challenged True ∧ ¬proposal «rav-yehudah-b-yechezkel» challenged False := by
  unfold objection proposal at *
  grind

end Talmud.WitnessChallenge
