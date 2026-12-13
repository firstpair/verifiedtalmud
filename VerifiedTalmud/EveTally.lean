import VerifiedTalmud.Catalog

namespace Talmud.EveTally
open Catalog
set_option autoImplicit false

def reckoning (p : Person) (a b c : Nat) := p=«eve» ∧ (7+a+b+c=10 ∧ 0<a ∧ 0<b ∧ 0<c)

theorem complete (a b c : Nat) (h : reckoning «eve» a b c) : a=1 ∧ b=1 ∧ c=1 := by
  unfold reckoning at *
  grind

theorem leaveOut (a b c : Nat) (h : reckoning «eve» a b c) : 7+a+b<10 ∧ 7+a+c<10 ∧ 7+b+c<10 := by
  unfold reckoning at *
  grind

end Talmud.EveTally
