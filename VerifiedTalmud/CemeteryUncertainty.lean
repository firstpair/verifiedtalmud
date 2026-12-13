import VerifiedTalmud.Catalog

namespace Talmud.CemeteryUncertainty
open Catalog

/- SOURCE: Nazir 17b:3–5.
MODELING: Ashi’s dilemma concerns shaving after taking the vow in impurity. Test two readings of the negative offering clause, not the final resolution. -/

def cemeteryUncertainty (p : Person) (shave : Prop) (offering : Prop) (explanatory : Prop) := p=«rav-ashi» ∧ (¬offering ∧ (shave ↔ ¬explanatory))

theorem criterion (offering : Prop) (explanatory : Prop) : cemeteryUncertainty «rav-ashi» True offering explanatory ↔ ¬offering ∧ ¬explanatory := by
  unfold cemeteryUncertainty at *
  grind

theorem consequence : cemeteryUncertainty «rav-ashi» True False False ∧ cemeteryUncertainty «rav-ashi» False False True := by
  unfold cemeteryUncertainty at *
  grind

end Talmud.CemeteryUncertainty
