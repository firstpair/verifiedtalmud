import VerifiedTalmud.Catalog

namespace Talmud.ShipPlankCover
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:1:6.
MODELING: Compare covering food or utensils with the added utensil-form condition of Rabbi La. No separate historical conclusion on half-pipes. -/

def cover (tools : Prop) (food : Prop) := tools ∨ food

def qualified (p : Person) (tools : Prop) (food : Prop) (form : Prop) := p=«rabbi-ila-jerusalem» ∧ (tools ∨ food) ∧ form

theorem additionalRestriction (tools : Prop) (food : Prop) (form : Prop) : cover tools food ∧ ¬qualified «rabbi-ila-jerusalem» tools food form ↔ ¬form ∧ (tools ∨ food) := by
  unfold cover qualified at *
  grind

theorem exchangeOfUses (tools : Prop) (food : Prop) (form : Prop) : qualified «rabbi-ila-jerusalem» tools food form ↔ qualified «rabbi-ila-jerusalem» food tools form := by
  unfold qualified at *
  grind

end Talmud.ShipPlankCover
