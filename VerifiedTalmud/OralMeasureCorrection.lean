import VerifiedTalmud.Catalog

namespace Talmud.OralMeasureCorrection
open Catalog

/- SOURCE: Yoma 80a:11.
MODELING: Test Yohanan's corrected scope under the objection that a written penalty is not exclusively oral. Measure and penalty indicate exclusively oral transmission. -/

def literal (p : Person) (measure : Prop) (penalty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ measure ∧ penalty

def corrected (p : Person) (measure : Prop) := p=«rabbi-yochanan-b-napacha» ∧ measure

def objection (penalty : Prop) (written : Prop) := written → ¬penalty

theorem objectionIsolated (measure : Prop) (penalty : Prop) (written : Prop) : objection penalty written → written → (corrected «rabbi-yochanan-b-napacha» measure ∧ ¬literal «rabbi-yochanan-b-napacha» measure penalty ↔ measure) := by
  unfold literal corrected objection at *
  grind

theorem whatADefenseCosts (measure : Prop) (penalty : Prop) (written : Prop) : literal «rabbi-yochanan-b-napacha» measure penalty → objection penalty written → ¬written := by
  unfold literal objection at *
  grind

end Talmud.OralMeasureCorrection
