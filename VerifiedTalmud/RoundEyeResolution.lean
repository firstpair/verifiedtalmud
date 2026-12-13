import VerifiedTalmud.Catalog

namespace Talmud.RoundEyeResolution
open Catalog

/- SOURCE: Bekhorot 40a:18–20.
MODELING: The text names the two parts without explicitly mapping them. Test one reconstruction of Yosef's resolution by allocating normal roundness to the dark part and anomalous roundness to the white. The contradiction depends on treating the two observations as concerning one feature. -/

def split (p : Person) (roundDark : Prop) (roundWhite : Prop) := p=«rav-yosef-b-chiyya» ∧ roundDark ∧ ¬roundWhite

def merged (roundDark : Prop) (roundWhite : Prop) := roundDark ↔ roundWhite

theorem independentFeatures (roundDark : Prop) (roundWhite : Prop) : split «rav-yosef-b-chiyya» roundDark roundWhite → ¬merged roundDark roundWhite := by
  unfold split merged at *
  grind

theorem ambiguityOfMereDifference (roundDark : Prop) (roundWhite : Prop) : ¬merged roundDark roundWhite → (split «rav-yosef-b-chiyya» roundDark roundWhite ↔ roundDark) ∧ (split «rav-yosef-b-chiyya» roundWhite roundDark ↔ ¬roundDark) := by
  unfold split merged at *
  grind

end Talmud.RoundEyeResolution
