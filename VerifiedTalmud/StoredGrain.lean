import VerifiedTalmud.Catalog

namespace Talmud.StoredGrain
open Catalog

/- SOURCE: Menachot 83b:10–15.
MODELING: Special denotes the omer and two loaves. Compare the Mishnah's requirements as stringent with the alternative retrospective validity of old grain. Apply the geographic requirement in both. -/

def ideal (special : Prop) (localCrop : Prop) (newCrop : Prop) := ¬special ∨ (localCrop ∧ newCrop)

def valid (special : Prop) (localCrop : Prop) := ¬special ∨ localCrop

theorem shortfallWithoutInvalidity (special : Prop) (localCrop : Prop) (newCrop : Prop) : valid special localCrop ∧ ¬ideal special localCrop newCrop ↔ special ∧ localCrop ∧ ¬newCrop := by
  unfold ideal valid at *
  grind

theorem changingOrigin (special : Prop) (newCrop : Prop) : ¬newCrop → (ideal special True newCrop ↔ ideal special False newCrop) ∧ (¬(valid special True ↔ valid special False) ↔ special) := by
  unfold ideal valid at *
  grind

end Talmud.StoredGrain
