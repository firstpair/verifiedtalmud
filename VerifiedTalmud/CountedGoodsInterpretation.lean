import VerifiedTalmud.Catalog

namespace Talmud.CountedGoodsInterpretation
open Catalog

/- SOURCE: Yevamot 81b:3.
MODELING: Use possibility of sale by unit and in bulk separately. Compare Yohanan's exclusive counting with Lakish's occasional counting. -/

def strictRule (p : Person) (byUnit : Prop) (bulk : Prop) := p=«rabbi-yochanan-b-napacha» ∧ byUnit ∧ ¬bulk

def broad (p : Person) (byUnit : Prop) := p=«rabbi-shimon-b-lakish» ∧ byUnit

theorem mixedSales (byUnit : Prop) (bulk : Prop) : ¬(strictRule «rabbi-yochanan-b-napacha» byUnit bulk ↔ broad «rabbi-shimon-b-lakish» byUnit) ↔ byUnit ∧ bulk := by
  unfold strictRule broad at *
  grind

theorem ordinaryExclusion (byUnit : Prop) (bulk : Prop) : ¬strictRule «rabbi-yochanan-b-napacha» byUnit bulk ∧ ¬broad «rabbi-shimon-b-lakish» byUnit ↔ ¬byUnit := by
  unfold strictRule broad at *
  grind

end Talmud.CountedGoodsInterpretation
