import VerifiedTalmud.Catalog

namespace Talmud.PriestlyMoiety
open Catalog
set_option autoImplicit false

def division (p : Person) (a t s : Nat) := p=«aaron» ∧ (a=s ∧ a+s=t)

theorem odd (a t s : Nat) (x : division «aaron» a t s) : t=2*a ∧ t % 2=0 := by
  unfold division at *
  grind

theorem individual (a t s b c : Nat) (x : division «aaron» a t s) (y : s=b+c) (z : 0<c) : b<a ∧ a-b=c := by
  unfold division at *
  grind

end Talmud.PriestlyMoiety
