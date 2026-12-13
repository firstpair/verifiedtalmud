import VerifiedTalmud.Catalog

namespace Talmud.DivergentOutdoorReports
open Catalog

/- SOURCE: Yoma 63a:7–10.
MODELING: Compare Dimi and Ravin's versions of Jeremiah reporting Johanan for the rest of the year. Record liability by original or changed designation without harmonizing the transmissions. -/

def dimi (p : Person) (ownLiable : Prop) (otherLiable : Prop) := p=«rav-dimi» ∧ ¬ownLiable ∧ ¬otherLiable

def ravinReport (p : Person) (ownLiable : Prop) (otherLiable : Prop) := p=«ravin» ∧ ownLiable ∧ otherLiable

theorem sharedInvariance (ownLiable : Prop) (otherLiable : Prop) : (dimi «rav-dimi» ownLiable otherLiable ∨ ravinReport «ravin» ownLiable otherLiable) ↔ (ownLiable ↔ otherLiable) := by
  unfold dimi ravinReport at *
  grind

theorem oneDatumDecides (ownLiable : Prop) (otherLiable : Prop) : (dimi «rav-dimi» ownLiable otherLiable ∨ ravinReport «ravin» ownLiable otherLiable) → (otherLiable ↔ ravinReport «ravin» ownLiable otherLiable) ∧ (¬otherLiable ↔ dimi «rav-dimi» ownLiable otherLiable) := by
  unfold dimi ravinReport at *
  grind

end Talmud.DivergentOutdoorReports
