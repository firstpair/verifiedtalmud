import VerifiedTalmud.Catalog

namespace Talmud.GranddaughterGrounds
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:6:4.
MODELING: Formalize the challenge by the permissive speaker as eliminating two proposed grounds. The passage leaves the assignment of positions to the two discussants open. -/

def grounds (maleLine : Prop) (maternal : Prop) (disqualified : Prop) := disqualified → maleLine ∨ maternal

def challenge (maleLine : Prop) (maternal : Prop) := ¬maleLine ∧ ¬maternal

theorem conditionalVindication (maleLine : Prop) (maternal : Prop) (disqualified : Prop) : grounds maleLine maternal disqualified → challenge maleLine maternal → ¬disqualified := by
  unfold grounds challenge at *
  grind

theorem whatDissentNeeds (maleLine : Prop) (maternal : Prop) (disqualified : Prop) : challenge maleLine maternal → (disqualified ↔ ¬grounds maleLine maternal disqualified) := by
  unfold grounds challenge at *
  grind

end Talmud.GranddaughterGrounds
