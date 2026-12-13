import VerifiedTalmud.Catalog

namespace Talmud.SanctifiedCourtReadings
open Catalog

/- SOURCE: Zevachim 60a:5–6.
MODELING: Compare the paired explanations for sanctification and smallness, without treating each explanatory choice as denial of the other physical facts. -/

def yehuda (p : Person) (floorService : Prop) (stoneSmall : Prop) := p=«rabbi-yehudah-b-ilai» ∧ floorService ∧ stoneSmall

def yose (p : Person) (altarSite : Prop) (copperSmall : Prop) := p=«rabbi-yose-b-chalafta» ∧ altarSite ∧ copperSmall

theorem insufficientCommonVerb (floorService : Prop) (altarSite : Prop) (copperSmall : Prop) (stoneSmall : Prop) : floorService → altarSite → (¬(yehuda «rabbi-yehudah-b-ilai» floorService stoneSmall ↔ yose «rabbi-yose-b-chalafta» altarSite copperSmall) ↔ (stoneSmall ↔ ¬copperSmall)) := by
  unfold yehuda yose at *
  grind

theorem determiningReferent (floorService : Prop) (altarSite : Prop) (copperSmall : Prop) (stoneSmall : Prop) : ¬floorService → (yehuda «rabbi-yehudah-b-ilai» floorService stoneSmall ∨ yose «rabbi-yose-b-chalafta» altarSite copperSmall) → copperSmall ∧ altarSite ∧ ¬yehuda «rabbi-yehudah-b-ilai» floorService stoneSmall := by
  unfold yehuda yose at *
  grind

end Talmud.SanctifiedCourtReadings
