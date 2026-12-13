import VerifiedTalmud.Catalog

namespace Talmud.SanctaResponsibilitySplit
open Catalog

/- SOURCE: Bava Metzia 58b:1–2.
MODELING: Test the proposed reconciliation in the restricted domain of sacrificial property. The two textual hooks operate on complementary cases of responsibility. -/

def reading (responsible : Prop) (included : Prop) (excluded : Prop) := (included ↔ responsible) ∧ (excluded ↔ ¬responsible)

def effect (included : Prop) (excluded : Prop) (liable : Prop) := (included → liable) ∧ (excluded → ¬liable)

theorem exhaustiveAssignment (responsible : Prop) (included : Prop) (excluded : Prop) : reading responsible included excluded → (included ∨ excluded) ∧ ¬(included ∧ excluded) := by
  unfold reading at *
  grind

theorem liabilityReconstructsResponsibility (responsible : Prop) (included : Prop) (excluded : Prop) (liable : Prop) : reading responsible included excluded → effect included excluded liable → (liable ↔ responsible) := by
  unfold reading effect at *
  grind

end Talmud.SanctaResponsibilitySplit
