import VerifiedTalmud.Catalog

namespace Talmud.GardenApproval
open Catalog

/- SOURCE: Bava Metzia 22a:10–11.
MODELING: Rava restricts the inference from pointing to better produce to teruma. This tests only that evidence of assent. -/

def gardenApproval (p : Person) (teruma : Prop) (directed : Prop) (better : Prop) := p=rava ∧ (teruma ∧ directed ∧ better)

theorem criterion (teruma : Prop) (directed : Prop) (better : Prop) (h : directed ∧ better) : ¬gardenApproval rava teruma directed better ↔ ¬teruma := by
  unfold gardenApproval at *
  grind

theorem consequence (teruma : Prop) (directed : Prop) : gardenApproval rava teruma directed True ∧ ¬gardenApproval rava teruma directed False ↔ teruma ∧ directed := by
  unfold gardenApproval at *
  grind

end Talmud.GardenApproval
