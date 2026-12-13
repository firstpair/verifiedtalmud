import VerifiedTalmud.Catalog

namespace Talmud.FootwearExceptions
open Catalog

/- SOURCE: Yoma 78b:10–11.
MODELING: The cold rationale and Samuel’s separate danger case as sufficient grounds, with no converse. -/

def first (mother : Prop) (cold : Prop) (permit : Prop) := mother → cold → permit

def second (p : Person) (risk : Prop) (permit : Prop) := p=«shmuel-(amora)» ∧ (risk → permit)

theorem jointTest (mother : Prop) (cold : Prop) (risk : Prop) (permit : Prop) : first mother cold permit ∧ second «shmuel-(amora)» risk permit ↔ ((mother ∧ cold) ∨ risk → permit) := by
  unfold first second at *
  grind

theorem discriminatingNeed (mother : Prop) (cold : Prop) (risk : Prop) (permit : Prop) : first mother cold permit ∧ ¬second «shmuel-(amora)» risk permit ↔ risk ∧ ¬permit ∧ ¬(mother ∧ cold) := by
  unfold first second at *
  grind

end Talmud.FootwearExceptions
