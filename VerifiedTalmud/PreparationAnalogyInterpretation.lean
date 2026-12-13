import VerifiedTalmud.Catalog

namespace Talmud.PreparationAnalogyInterpretation
open Catalog

/- SOURCE: Shabbat 19b:3.
MODELING: Use Yohanan's distinction between two stages of preparation, reading the present items as comparable to the group still needing pounding. The conditions are necessary limits on disagreement. -/

def scope (p : Person) (pounding : Prop) (grinding : Prop) (disagreement : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (pounding → ¬disagreement) ∧ (disagreement → grinding)

theorem essentialDistinction (pounding : Prop) (grinding : Prop) (disagreement : Prop) : scope «rabbi-yochanan-b-napacha» pounding grinding disagreement → disagreement → grinding ∧ ¬pounding := by
  unfold scope at *
  grind

theorem aMissingComparison (pounding : Prop) (grinding : Prop) (disagreement : Prop) : scope «rabbi-yochanan-b-napacha» pounding grinding disagreement → (grinding → pounding) → ¬disagreement := by
  unfold scope at *
  grind

end Talmud.PreparationAnalogyInterpretation
