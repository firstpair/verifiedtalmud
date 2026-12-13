import VerifiedTalmud.Catalog

namespace Talmud.OrchardDelay
open Catalog
set_option autoImplicit false

def harvest (p : Person) (r f t : Nat) := p=«rabbi-yannai» ∧ (r≤f ∧ f≤t)

theorem timely (r f t : Nat) (x : harvest «rabbi-yannai» r f t) (h : t=f) : (r=t ↔ ¬(r<f)) ∧ (r<f → 0<t-r) := by
  unfold harvest at *
  grind

theorem imitation (r f t k : Nat) (x : harvest «rabbi-yannai» r f t) (q : 0<k) : harvest «rabbi-yannai» r (f+k) (t+k) ∧ (t+k-r)=(t-r)+k := by
  unfold harvest at *
  grind

end Talmud.OrchardDelay
