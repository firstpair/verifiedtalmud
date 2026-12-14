import VerifiedTalmud.Catalog

namespace Talmud.CourtScribePair
open Catalog

/- SOURCE: Gittin 19b:7.
MODELING: The specific reliance explanation based on awe is restricted to Nahman with judicial scribes. Do not generalize to Elazar's separate precedent. -/

def conditionRule (p : Person) (nachman : Prop) (court : Prop) (rely : Prop) := p=«rav-nachman-b-yaakov» ∧ (rely ↔ nachman ∧ court)

theorem neitherAlone (nachman : Prop) (court : Prop) (rely : Prop) : conditionRule «rav-nachman-b-yaakov» nachman court rely → ¬(nachman ↔ court) → ¬rely := by
  unfold conditionRule at *
  grind

theorem recognizingTheReader (nachman : Prop) (court : Prop) (rely : Prop) : conditionRule «rav-nachman-b-yaakov» nachman court rely → nachman → (court ↔ rely) := by
  unfold conditionRule at *
  grind

end Talmud.CourtScribePair
