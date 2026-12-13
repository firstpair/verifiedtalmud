import VerifiedTalmud.Catalog

namespace Talmud.TwoWholeheartedPromises
open Catalog

/- SOURCE: Nedarim 32a:10–11.
MODELING: The two homilies give separate consequences of the same antecedent. Test their logical conjunction only, without interpreting success as a measured prediction. -/

def first (whole : Prop) (reciprocal : Prop) := whole → reciprocal

def second (whole : Prop) (success : Prop) := whole → success

theorem crosscheck (whole : Prop) (reciprocal : Prop) (success : Prop) : first whole reciprocal → second whole success → ¬(reciprocal ↔ success) → ¬whole := by
  unfold first second at *
  grind

theorem neitherConsequenceImpliesTheOther (whole : Prop) : ¬whole → first whole True ∧ second whole False ∧ first whole False ∧ second whole True := by
  unfold first second at *
  grind

end Talmud.TwoWholeheartedPromises
