import VerifiedTalmud.Catalog

namespace Talmud.RecessAndCorner
open Catalog

/- SOURCE: Shabbat 7b:5.
MODELING: Limit to the two locations in Rava's objection. The uniform rule is the premise he tests against Abaye, not a final ruling by Rava. Reconstruct Abaye's distinction as classifying adjacent spaces by convenient use. Do not infer a universal spatial classification. -/

def reply (p : Person) (adjacent : Prop) (easy : Prop) (publicStatus : Prop) := p=abaye ∧ adjacent ∧ (publicStatus ↔ easy)

def uniform (p : Person) (adjacent : Prop) (publicStatus : Prop) := p=rava ∧ adjacent ∧ publicStatus

theorem limitOfAdjacency (adjacent : Prop) (easy : Prop) (publicStatus : Prop) : reply abaye adjacent easy publicStatus → (¬uniform rava adjacent publicStatus ↔ ¬easy) := by
  unfold reply uniform at *
  grind

theorem contrastingTwoSites (a : Prop) (b x y : Prop) : reply abaye True a x → reply abaye True b y → (¬(x ↔ y) ↔ ¬(a ↔ b)) := by
  unfold reply at *
  grind

end Talmud.RecessAndCorner
