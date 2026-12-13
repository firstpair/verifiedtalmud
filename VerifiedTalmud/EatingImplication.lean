import VerifiedTalmud.Catalog

namespace Talmud.EatingImplication
open Catalog

/- SOURCE: Pesachim 23b:9–10.
MODELING: The discussion of Joshua ben Levi’s question distinguishes deriving an eating prohibition from deriving a benefit prohibition. Include a separate possible source, without assuming its success. -/

def eatingImplication (p : Person) (eating : Prop) (bridge : Prop) (separate : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (separate ∨ (eating ∧ bridge))

theorem criterion (separate : Prop) : eatingImplication «rabbi-yehoshua-b-levi» True False separate ↔ separate := by
  unfold eatingImplication at *
  grind

theorem consequence (eating : Prop) (separate : Prop) : eatingImplication «rabbi-yehoshua-b-levi» eating True separate ∧ ¬eatingImplication «rabbi-yehoshua-b-levi» eating False separate ↔ eating ∧ ¬separate := by
  unfold eatingImplication at *
  grind

end Talmud.EatingImplication
