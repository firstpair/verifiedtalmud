import VerifiedTalmud.Catalog

namespace Talmud.SolidAndLiquidDomains
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 2:1:2.
MODELING: Yonah limits the classification of solidified blood to the two impurity categories. Test a cross-domain inference making liability depend on either category. -/

def reading (p : Person) (solid : Prop) (food : Prop) (drink : Prop) := p=«rabbi-yonah» ∧ (solid → ¬food ∧ ¬drink)

def transfer (food : Prop) (drink : Prop) (liable : Prop) := liable → food ∨ drink

theorem crossdomainObstruction (solid : Prop) (food : Prop) (drink : Prop) (liable : Prop) : reading «rabbi-yonah» solid food drink → solid → liable → ¬transfer food drink liable := by
  unfold reading transfer at *
  grind

theorem whatRetainingTheInferenceCosts (solid : Prop) (food : Prop) (drink : Prop) (liable : Prop) : reading «rabbi-yonah» solid food drink → transfer food drink liable → liable → ¬solid ∧ (food ∨ drink) := by
  unfold reading transfer at *
  grind

end Talmud.SolidAndLiquidDomains
