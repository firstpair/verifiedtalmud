import VerifiedTalmud.Catalog

namespace Talmud.StandingHarvest
open Catalog

/- SOURCE: Sotah 45a:13–14.
MODELING: Model the distinct textual routes. In Yehuda’s reconstruction the harvest analogy handles covered sheaves while the field phrase handles standing grain. The Rabbis use another phrase for the latter. -/

def judah (p : Person) (analogy : Prop) (field : Prop) (coveredExcluded : Prop) (standingIncluded : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (coveredExcluded ↔ analogy) ∧ (standingIncluded ↔ field)

def rabbis (otherVerse : Prop) (standingIncluded : Prop) := standingIncluded ↔ otherVerse

theorem commonInclusion (analogy : Prop) (field : Prop) (otherVerse : Prop) (coveredExcluded : Prop) (standingIncluded : Prop) : judah «rabbi-yehudah-b-ilai» analogy field coveredExcluded standingIncluded → (rabbis otherVerse standingIncluded ↔ (field ↔ otherVerse)) := by
  unfold judah rabbis at *
  grind

theorem separateFunctions  : judah «rabbi-yehudah-b-ilai» True False True False ∧ judah «rabbi-yehudah-b-ilai» True True True True ∧ ¬judah «rabbi-yehudah-b-ilai» True False False True := by
  unfold judah at *
  grind

end Talmud.StandingHarvest
