import VerifiedTalmud.Catalog

namespace Talmud.OccupiedRoost
open Catalog

/- SOURCE: Shabbat 45b:5–6.
MODELING: Compare the two reported interpretations of Shimon in the suggested resolutions of Yohanan's roost answer. Treat an egg as sufficient in both reconstructions. -/

def marReport (p : Person) (chick : Prop) (egg : Prop) := p=rav ∧ (chick ∨ egg)

def alternate (p : Person) (egg : Prop) := p=rava ∧ egg

theorem limitOfTheFirstResolution (chick : Prop) (egg : Prop) : marReport rav chick egg ∧ ¬alternate rava egg ↔ chick ∧ ¬egg := by
  unfold marReport alternate at *
  grind

theorem evidenceCommonToBoth (egg : Prop) : (marReport rav False egg ∧ alternate rava egg) ↔ egg := by
  unfold marReport alternate at *
  grind

end Talmud.OccupiedRoost
