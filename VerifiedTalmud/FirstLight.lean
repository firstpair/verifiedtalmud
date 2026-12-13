import VerifiedTalmud.Catalog

namespace Talmud.FirstLight
open Catalog
set_option autoImplicit false

def light (p : Person) (f n d : Nat) := p=«rabbi-levi» ∧ (f=12 ∧ n=12 ∧ d=12)

theorem division (f n d : Nat) (x : light «rabbi-levi» f n d) : 2*f=n+d ∧ f+n+d=36 := by
  unfold light at *
  grind

theorem midpoint (f n d : Nat) (x : light «rabbi-levi» f n d) (t : Nat) (h : 2*t=f+n+d) : f<t ∧ t<f+n ∧ t-f=f+n-t := by
  unfold light at *
  grind

end Talmud.FirstLight
