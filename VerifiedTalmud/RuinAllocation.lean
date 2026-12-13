import VerifiedTalmud.Catalog

namespace Talmud.RuinAllocation
open Catalog
set_option autoImplicit false

def ruins (p : Person) (a b : Nat) (j : Prop) := p=«rabbi-elazar-b-shimon» ∧ (a=1 ∧ (j ∧ b=1 ∨ ¬j ∧ b=2))

theorem total (a b : Nat) (j : Prop) (x : ruins «rabbi-elazar-b-shimon» a b j) : (a+b=2 ↔ j) ∧ (a+b=3 ↔ ¬j) := by
  unfold ruins at *
  grind

theorem balance (a b : Nat) (j : Prop) (x : ruins «rabbi-elazar-b-shimon» a b j) : (a=b ↔ j) ∧ (a<b → b-a=1) := by
  unfold ruins at *
  grind

end Talmud.RuinAllocation
