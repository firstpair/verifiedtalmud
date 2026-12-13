import VerifiedTalmud.Catalog

namespace Talmud.AmenMilestone
open Catalog

/- SOURCE: Sanhedrin 110b:13–14.
MODELING: Compare the reported thresholds for a child reaching both milestones. Event dates enter as parameters, no universal chronology. -/

def first (p : Person) (circumcision : Nat) (now : Nat) := p=«rav-nahman-b-yitzhak» ∧ circumcision≤now

def second (p : Person) (amen : Nat) (now : Nat) := p=«rabbi-meir» ∧ amen≤now

theorem beforeSpeech (circumcision : Nat) (amen : Nat) (now : Nat) : first «rav-nahman-b-yitzhak» circumcision now ∧ ¬second «rabbi-meir» amen now ↔ circumcision≤now ∧ now<amen := by
  unfold first second at *
  grind

theorem latestCriterion (circumcision : Nat) (amen : Nat) (now : Nat) : first «rav-nahman-b-yitzhak» circumcision now ∧ second «rabbi-meir» amen now ↔ (circumcision≤amen ∧ amen≤now) ∨ (amen≤circumcision ∧ circumcision≤now) := by
  unfold first second at *
  grind

end Talmud.AmenMilestone
