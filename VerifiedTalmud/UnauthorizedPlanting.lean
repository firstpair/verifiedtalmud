import VerifiedTalmud.Catalog

namespace Talmud.UnauthorizedPlanting
open Catalog

/- SOURCE: Bava Metzia 101a:17–18.
MODELING: Model Pappa's reconciliation. The lower appraisal is the minimum of expense and improvement. The ordinary planting charge is an independent market appraisal. -/

def appraisal (p : Person) (cost : Nat) (gain : Nat) (market : Nat) (award : Nat) (intended : Prop) := p=«rav-pappa» ∧ (intended → award=market) ∧ (¬intended → award=min cost gain)

theorem hiddenClassification (cost : Nat) (gain : Nat) (market : Nat) (award : Nat) : appraisal «rav-pappa» cost gain market award True ∧ appraisal «rav-pappa» cost gain market award False ↔ award=market ∧ market=min cost gain := by
  unfold appraisal at *
  grind

theorem diagnosticExcess (cost : Nat) (gain : Nat) (market : Nat) (award : Nat) (intended : Prop) : appraisal «rav-pappa» cost gain market award intended → cost<award ∨ gain<award → intended ∧ award=market := by
  unfold appraisal at *
  grind

end Talmud.UnauthorizedPlanting
