import VerifiedTalmud.Catalog

namespace Talmud.DoubleLivelihood
open Catalog
set_option autoImplicit false

def promise (p : Person) (a b : Nat) := p=«rabbi-elazar-hakappar» ∧ (b=a+a)

theorem gain (a b : Nat) (x : promise «rabbi-elazar-hakappar» a b) : b-a=a ∧ (a<b ↔ 0<a) := by
  unfold promise at *
  grind

theorem comparison (a b c d : Nat) (x : promise «rabbi-elazar-hakappar» a b) (h : promise «rabbi-elazar-hakappar» c d) : (b<d ↔ a<c) ∧ b-d=(a-c)+(a-c) := by
  unfold promise at *
  grind

end Talmud.DoubleLivelihood
