import VerifiedTalmud.Catalog

namespace Talmud.ClauseContrast
open Catalog

/- SOURCE: Niddah 64b:8.
MODELING: Model Nahman bar Isaac’s contrast of clauses as a distinction in one branch and invariance in the other. Variables encode a common binary answer. -/

def contrast (p : Person) (earlierSeen : Prop) (earlierUnseen : Prop) (laterSeen : Prop) (laterUnseen : Prop) := p=«rav-nahman-b-yitzhak» ∧ (earlierSeen ↔ earlierUnseen) ∧ ¬(laterSeen ↔ laterUnseen)

theorem necessaryDifference (earlierSeen : Prop) (earlierUnseen : Prop) (laterSeen : Prop) (laterUnseen : Prop) : contrast «rav-nahman-b-yitzhak» earlierSeen earlierUnseen laterSeen laterUnseen → ¬(earlierSeen ↔ laterSeen) ∨ ¬(earlierUnseen ↔ laterUnseen) := by
  unfold contrast at *
  grind

theorem exclusiveAgreement (earlierSeen : Prop) (earlierUnseen : Prop) (laterSeen : Prop) (laterUnseen : Prop) : contrast «rav-nahman-b-yitzhak» earlierSeen earlierUnseen laterSeen laterUnseen → ((earlierSeen ↔ laterSeen) ↔ ¬(earlierUnseen ↔ laterUnseen)) := by
  unfold contrast at *
  grind

end Talmud.ClauseContrast
