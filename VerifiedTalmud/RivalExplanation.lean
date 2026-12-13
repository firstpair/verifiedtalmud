import VerifiedTalmud.Catalog

namespace Talmud.RivalExplanation
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:5:6.
MODELING: Lakish suggests a special Akiva reading of the Mishnah. Model sufficiency of each account, then explicitly add exhaustiveness for the stronger inference. -/

def alternative (p : Person) (specialRule : Prop) (invalid : Prop) := p=«rabbi-shimon-b-lakish» ∧ (specialRule → invalid)

def broad (generalRule : Prop) (invalid : Prop) := generalRule → invalid

theorem underdetermination (generalRule : Prop) (specialRule : Prop) (invalid : Prop) : specialRule → ¬generalRule → (alternative «rabbi-shimon-b-lakish» specialRule invalid ∧ broad generalRule invalid ↔ invalid) := by
  unfold alternative broad at *
  grind

theorem missingPremise (generalRule : Prop) (specialRule : Prop) (invalid : Prop) : alternative «rabbi-shimon-b-lakish» specialRule invalid → broad generalRule invalid → (invalid → generalRule ∨ specialRule) → ((invalid → generalRule) ↔ (specialRule → generalRule)) := by
  unfold alternative broad at *
  grind

end Talmud.RivalExplanation
