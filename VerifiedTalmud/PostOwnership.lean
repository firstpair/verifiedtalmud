import VerifiedTalmud.Catalog

namespace Talmud.PostOwnership
open Catalog

/- SOURCE: Nedarim 47a:2.
MODELING: Rava infers that a prohibition can survive the property leaving its owner when death is expressly covered. Assume a valid original restriction. -/

def postOwnership (p : Person) (alive : Prop) (extended : Prop) := p=rava ∧ (alive ∨ extended)

theorem criterion (alive : Prop) : postOwnership rava alive True ∧ ¬postOwnership rava alive False ↔ ¬alive := by
  unfold postOwnership at *
  grind

theorem consequence (extended : Prop) : postOwnership rava True extended ∧ postOwnership rava False extended ↔ extended := by
  unfold postOwnership at *
  grind

end Talmud.PostOwnership
