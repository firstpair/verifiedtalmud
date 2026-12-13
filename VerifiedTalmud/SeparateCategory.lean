import VerifiedTalmud.Catalog

namespace Talmud.SeparateCategory
open Catalog

/- SOURCE: Sanhedrin 64a:18.
MODELING: Compare the two proposed scopes for the special category, leaving all act requirements fixed. -/

def first (specific : Prop) (other : Prop) := specific ∨ other

def second (p : Person) (specific : Prop) := p=«rabbi-elazar-b-shimon» ∧ specific

theorem disputeWitness (specific : Prop) (other : Prop) : first specific other ∧ ¬second «rabbi-elazar-b-shimon» specific ↔ other ∧ ¬specific := by
  unfold first second at *
  grind

theorem exhaustiveDivision (specific : Prop) (other : Prop) : specific ∨ other → ((first specific other ↔ second «rabbi-elazar-b-shimon» specific) ↔ specific) := by
  unfold first second at *
  grind

end Talmud.SeparateCategory
