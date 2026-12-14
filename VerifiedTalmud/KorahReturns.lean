import VerifiedTalmud.Catalog

namespace Talmud.KorahReturns
open Catalog
set_option autoImplicit false

def cycle (p : Person) (b d n : Nat) := p=«moses» ∧ (d=b+30*n)

theorem successive (b d n f m : Nat) (x : cycle «moses» b d n) (y : cycle «moses» b f m) (h : d<f) : n<m ∧ 30≤f-d ∧ f-d=30*(m-n) := by
  unfold cycle at *
  grind

theorem one_cycle (b d n f m : Nat) (x : cycle «moses» b d n) (y : cycle «moses» b f m) (h : d<f ∧ f<d+60) : f=d+30 ∧ m=n+1 := by
  unfold cycle at *
  grind

end Talmud.KorahReturns
