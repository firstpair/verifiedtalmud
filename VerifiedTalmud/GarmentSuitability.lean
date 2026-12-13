import VerifiedTalmud.Catalog

namespace Talmud.GarmentSuitability
open Catalog

/- SOURCE: Ketubot 48a:1.
MODELING: Take the opposing age and seasonal examples as binary alternatives. Keep the identity of Rabbi Eliezer ben Yaakov unresolved. -/

def proper (young : Prop) (youngStyle : Prop) (summer : Prop) (newClothes : Prop) := (young ↔ youngStyle) ∧ (summer ↔ ¬newClothes)

theorem garmentChange (y : Prop) (a b s x z : Prop) : proper y a s x → proper y b s z → (a ↔ b) ∧ (x ↔ z) := by
  unfold proper at *
  grind

theorem seasonAlone (young : Prop) (youngStyle : Prop) (summer : Prop) (newClothes : Prop) : proper young youngStyle summer newClothes → proper young youngStyle (¬summer) (¬newClothes) ∧ ¬proper young youngStyle (¬summer) newClothes := by
  unfold proper at *
  grind

end Talmud.GarmentSuitability
