import VerifiedTalmud.Catalog

namespace Talmud.LocalRumorPractices
open Catalog

/- SOURCE: Gittin 89a:15–17.
MODELING: Compare Rav Yosef's local reconciliation. The verdict concerns the contested rumor under discussion, not every report. -/

def localRule (p : Person) (sura : Prop) (nehardea : Prop) (suppress : Prop) := p=«rav-yosef-b-chiyya» ∧ (sura → suppress) ∧ (nehardea → ¬suppress)

theorem differentLocalities (sura : Prop) (nehardea : Prop) (suppress : Prop) : localRule «rav-yosef-b-chiyya» sura nehardea suppress → ¬(sura ∧ nehardea) := by
  unfold localRule at *
  grind

theorem inferringTheSetting (sura : Prop) (nehardea : Prop) (suppress : Prop) : localRule «rav-yosef-b-chiyya» sura nehardea suppress → sura ∨ nehardea → (suppress ↔ sura) ∧ (¬suppress ↔ nehardea) := by
  unfold localRule at *
  grind

end Talmud.LocalRumorPractices
