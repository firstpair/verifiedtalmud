import VerifiedTalmud.Catalog

namespace Talmud.FishAndRadish
open Catalog

/- SOURCE: Chullin 111b:18.
MODELING: Contrast Abaye's fish with meat bowl and radish with meat knife. Restrict the produce alternatives to these two. Other combinations are left open. -/

def pair (p : Person) (fish : Prop) (bowl : Prop) (knife : Prop) (allowed : Prop) := p=abaye ∧ (fish ∧ bowl → allowed) ∧ (¬fish ∧ knife → ¬allowed)

theorem oppositeRulings (fish : Prop) (bowl : Prop) (knife : Prop) (allowed : Prop) : (fish → bowl) → (¬fish → knife) → pair abaye fish bowl knife allowed → (allowed ↔ fish) := by
  unfold pair at *
  grind

theorem limitOfAnalogy  : pair abaye False True False True ∧ pair abaye False True False False := by
  unfold pair at *
  grind

end Talmud.FishAndRadish
