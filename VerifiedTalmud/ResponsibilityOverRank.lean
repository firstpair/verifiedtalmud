import VerifiedTalmud.Catalog

namespace Talmud.ResponsibilityOverRank
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 6:6:6.
MODELING: Model Shimon and Huna's responsibility test across sacrificial rank and fitness. Compare hypothetical tests based on rank and fitness instead. -/

def responsibility (p : Person) (responsible : Prop) (neighbor : Prop) := p=«rav-huna» ∧ (neighbor ↔ responsible)

def quality (valid : Prop) (neighbor : Prop) := neighbor ↔ valid

def rank (high : Prop) (neighbor : Prop) := neighbor ↔ high

theorem jointMismatch (responsible : Prop) (valid : Prop) (high : Prop) (neighbor : Prop) : responsibility «rav-huna» responsible neighbor → (¬quality valid neighbor ∧ ¬rank high neighbor ↔ (valid ↔ high) ∧ ¬(valid ↔ responsible)) := by
  unfold responsibility quality rank at *
  grind

theorem mixedRanks (responsible : Prop) (valid : Prop) (high : Prop) (neighbor : Prop) : responsibility «rav-huna» responsible neighbor → ¬(valid ↔ high) → (quality valid neighbor ↔ ¬rank high neighbor) := by
  unfold responsibility quality rank at *
  grind

end Talmud.ResponsibilityOverRank
