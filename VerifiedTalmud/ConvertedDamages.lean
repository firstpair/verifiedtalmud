import VerifiedTalmud.Catalog

namespace Talmud.ConvertedDamages
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:1:3.
MODELING: Compare Hiyya’s reported recovery with the Caesarean loan explanation. Origin rather than current form controls grade in the answer. Limit the model to encumbered recoveries. -/

def recovery (p : Person) (damage : Prop) (encumbered : Prop) := p=«rabbi-chiyya» ∧ damage ∧ encumbered

def bestByForm (damage : Prop) (loan : Prop) (encumbered : Prop) := damage ∧ encumbered ∧ ¬loan

theorem conversionEffect (damage : Prop) (loan : Prop) (encumbered : Prop) : recovery «rabbi-chiyya» damage encumbered → (¬bestByForm damage loan encumbered ↔ loan) := by
  unfold recovery bestByForm at *
  grind

theorem noConverseGap (damage : Prop) (loan : Prop) (encumbered : Prop) : bestByForm damage loan encumbered → recovery «rabbi-chiyya» damage encumbered := by
  unfold recovery bestByForm at *
  grind

end Talmud.ConvertedDamages
