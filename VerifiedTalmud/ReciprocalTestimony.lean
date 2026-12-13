import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalTestimony
open Catalog

/- SOURCE: Sanhedrin 28b:8.
MODELING: Hisda’s case of the two fathers. Treat the marriage connection as insufficient to disqualify either direction. Independent obstacles may vary by witness. -/

def first (p : Person) (related : Prop) (firstBar : Prop) := p=«rav-chisda» ∧ related ∧ ¬firstBar

def second (p : Person) (related : Prop) (secondBar : Prop) := p=«rav-chisda» ∧ related ∧ ¬secondBar

theorem asymmetryDiagnostic (related : Prop) (firstBar : Prop) (secondBar : Prop) : first «rav-chisda» related firstBar ∧ ¬second «rav-chisda» related secondBar ↔ related ∧ ¬firstBar ∧ secondBar := by
  unfold first second at *
  grind

theorem sharedObstacle (related : Prop) (firstBar : Prop) (secondBar : Prop) : (firstBar ↔ secondBar) → (first «rav-chisda» related firstBar ↔ second «rav-chisda» related secondBar) := by
  unfold first second at *
  grind

end Talmud.ReciprocalTestimony
