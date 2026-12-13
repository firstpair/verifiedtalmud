import VerifiedTalmud.Catalog

namespace Talmud.WidowStandard
open Catalog
set_option autoImplicit false

def continued (p : Person) (a b c x y z : Nat) := p=«rabbi-elazar-b-yose» ∧ (a=x ∧ b=y ∧ c=z)

theorem bundle (a b c x y z : Nat) (h : continued «rabbi-elazar-b-yose» a b c x y z) : x+y+z=a+b+c ∧ x+y=a+b := by
  unfold continued at *
  grind

theorem substitution (a b c k : Nat) (x : k>0) (y : k≤b) : a+k+(b-k)+c=a+b+c ∧ ¬continued «rabbi-elazar-b-yose» a b c (a+k) (b-k) c := by
  unfold continued at *
  grind

end Talmud.WidowStandard
