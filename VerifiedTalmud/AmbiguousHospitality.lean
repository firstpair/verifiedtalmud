import VerifiedTalmud.Catalog

namespace Talmud.AmbiguousHospitality
open Catalog

/- SOURCE: Shabbat 74a:6.
MODELING: Represent the two motivations Rav Dimi leaves open for serving the unselected basket. Assume the observed act has at least one stated explanation. Do not assume they are exclusive. -/

def observation (p : Person) (generous : Prop) (restrictive : Prop) (basket : Prop) := p=«rav-dimi» ∧ basket ∧ (basket → generous ∨ restrictive)

theorem legalConclusionNeedsExclusion (generous : Prop) (restrictive : Prop) (basket : Prop) : observation «rav-dimi» generous restrictive basket → (¬generous → restrictive) ∧ observation «rav-dimi» True False basket := by
  unfold observation at *
  grind

theorem whatTheActSettles (generous : Prop) (basket : Prop) : observation «rav-dimi» generous True basket ∧ observation «rav-dimi» generous False basket ↔ basket ∧ generous := by
  unfold observation at *
  grind

end Talmud.AmbiguousHospitality
