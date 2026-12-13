import VerifiedTalmud.Catalog

namespace Talmud.PresumptionSymmetry
open Catalog

/- SOURCE: Yevamot 30b:9–12.
MODELING: Abaye challenges the asymmetry of applying Rabbah’s presumption in doubtful divorce but not betrothal. Test stringency as a distinct override. -/

def presumptionSymmetry (p : Person) (prior : Prop) (doubtful : Prop) (overrideRule : Prop) := p=abaye ∧ (prior ∧ (¬doubtful ∨ ¬overrideRule))

theorem criterion (prior : Prop) (doubtful : Prop) : presumptionSymmetry abaye prior doubtful False ∧ ¬presumptionSymmetry abaye prior doubtful True ↔ prior ∧ doubtful := by
  unfold presumptionSymmetry at *
  grind

theorem consequence (doubtful : Prop) (overrideRule : Prop) : ¬presumptionSymmetry abaye True doubtful overrideRule ↔ doubtful ∧ overrideRule := by
  unfold presumptionSymmetry at *
  grind

end Talmud.PresumptionSymmetry
