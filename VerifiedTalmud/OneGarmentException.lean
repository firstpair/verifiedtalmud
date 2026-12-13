import VerifiedTalmud.Catalog

namespace Talmud.OneGarmentException
open Catalog

/- SOURCE: Beitzah 32b:5–6.
MODELING: Compare the baraita's three descriptions with the variant list. Apply Rav Hisda's statement about dependence as one sufficient case of the shared description. -/

def rabbinic (dependent : Prop) (dominated : Prop) (afflicted : Prop) := dependent ∨ dominated ∨ afflicted

def variant (dependent : Prop) (dominated : Prop) (afflicted : Prop) (oneGarment : Prop) := dependent ∨ dominated ∨ afflicted ∨ oneGarment

def reliance (p : Person) (dependent : Prop) := p=«rav-chisda» ∧ dependent

theorem additionalSubjects (dependent : Prop) (dominated : Prop) (afflicted : Prop) (oneGarment : Prop) : variant dependent dominated afflicted oneGarment ∧ ¬rabbinic dependent dominated afflicted ↔ oneGarment ∧ ¬dependent ∧ ¬dominated ∧ ¬afflicted := by
  unfold rabbinic variant at *
  grind

theorem overlapCondition (dependent : Prop) (dominated : Prop) (afflicted : Prop) (oneGarment : Prop) : reliance «rav-chisda» dependent → rabbinic dependent dominated afflicted ∧ variant dependent dominated afflicted oneGarment := by
  unfold rabbinic variant reliance at *
  grind

end Talmud.OneGarmentException
