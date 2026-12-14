import VerifiedTalmud.Catalog

namespace Talmud.MobilityRejoinder
open Catalog

/- SOURCE: Bava Batra 68a:4–6.
MODELING: Model Ashi's rebuttal to classification from a default city sale. The proposed distinction excludes self-moving items from automatic inclusion even if assimilated to land. -/

def counter (p : Person) (land : Prop) (moves : Prop) (included : Prop) := p=«rav-ashi» ∧ (included ↔ land ∧ ¬moves)

theorem inferenceLimit (land : Prop) (moves : Prop) (included : Prop) : counter «rav-ashi» land moves included → ¬moves → (¬included ↔ ¬land) := by
  unfold counter at *
  grind

theorem independence (moves : Prop) : moves → counter «rav-ashi» True moves False ∧ counter «rav-ashi» False moves False := by
  unfold counter at *
  grind

end Talmud.MobilityRejoinder
