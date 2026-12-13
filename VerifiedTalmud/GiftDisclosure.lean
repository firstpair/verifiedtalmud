import VerifiedTalmud.Catalog

namespace Talmud.GiftDisclosure
open Catalog

/- SOURCE: Shabbat 10b:4–5.
MODELING: Apply the explanation about discovery to Rav’s notice rule. Treat gift and its reward as distinct information for the Sabbath example. -/

def simple (visible : Prop) (notice : Prop) := ¬visible → notice

def full (p : Person) (visible : Prop) (rewardVisible : Prop) (notice : Prop) := p=rav ∧ (¬visible ∨ ¬rewardVisible → notice)

theorem hiddenReward (visible : Prop) (rewardVisible : Prop) (notice : Prop) : simple visible notice ∧ ¬full rav visible rewardVisible notice ↔ visible ∧ ¬rewardVisible ∧ ¬notice := by
  unfold simple full at *
  grind

theorem withoutNotice (visible : Prop) (rewardVisible : Prop) (notice : Prop) : full rav visible rewardVisible notice → ¬notice → visible ∧ rewardVisible := by
  unfold full at *
  grind

end Talmud.GiftDisclosure
