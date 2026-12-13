import VerifiedTalmud.Catalog

namespace Talmud.HearsayDirection
open Catalog

/- SOURCE: Bekhorot 36a:3.
MODELING: Distinguish the necessary condition in Ashi’s wording from the sufficiency inference given in English. -/

def restriction (p : Person) (hearsay : Prop) (woman : Prop) := p=«rav-ashi» ∧ (hearsay → woman)

def extension (hearsay : Prop) (woman : Prop) := woman → hearsay

theorem twoDirections (hearsay : Prop) (woman : Prop) : restriction «rav-ashi» hearsay woman ∧ extension hearsay woman ↔ (hearsay ↔ woman) := by
  unfold restriction extension at *
  grind

theorem gapCase (hearsay : Prop) (woman : Prop) : restriction «rav-ashi» hearsay woman ∧ ¬extension hearsay woman ↔ woman ∧ ¬hearsay := by
  unfold restriction extension at *
  grind

end Talmud.HearsayDirection
