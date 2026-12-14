import VerifiedTalmud.Catalog

namespace Talmud.FiveActsOneLapse
open Catalog
set_option autoImplicit false

def answers (p : Person) (n : Nat) (a : Prop) := p=«rabbi-elazar-b-shimon» ∧ (a ∧ n=5 ∨ ¬a ∧ n=1)

theorem inference (n : Nat) (a : Prop) (h : answers «rabbi-elazar-b-shimon» n a) : (1<n ↔ a) ∧ (n<5 ↔ ¬a) := by
  unfold answers at *
  grind

theorem difference (n m : Nat) (a b : Prop) (h : answers «rabbi-elazar-b-shimon» n a) (k : answers «rabbi-elazar-b-shimon» m b) : (n>m ↔ a ∧ ¬b) ∧ (n≠m → n+m=6) := by
  unfold answers at *
  grind

end Talmud.FiveActsOneLapse
