import VerifiedTalmud.Catalog

namespace Talmud.WornShoeDomains
open Catalog

/- SOURCE: Shabbat 141b:6–7.
MODELING: Outside concerns an oversized cloak versus shoe. Prior and valid concern prospective use and retrospective validity in the separate worn-shoe case. Test uniformity assumptions without merging the cases. -/

def sizeRule (cloak : Prop) (outside : Prop) := outside ↔ cloak

def wearRule (prior : Prop) (valid : Prop) := ¬prior ∧ valid

theorem sizeAloneFails  : ∀ b : Prop, ¬(sizeRule True b ∧ sizeRule False b) := by
  unfold sizeRule at *
  grind

theorem twoUsesOfPermission (cloak : Prop) (outside : Prop) (prior : Prop) (valid : Prop) : sizeRule cloak outside → wearRule prior valid → ((outside ↔ prior) ↔ ¬(outside ↔ valid)) := by
  unfold sizeRule wearRule at *
  grind

end Talmud.WornShoeDomains
