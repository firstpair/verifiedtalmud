import VerifiedTalmud.Catalog

namespace Talmud.SubscriptionRemainder
open Catalog
set_option autoImplicit false

def remainder (p : Person) (t f r s : Nat) := p=«rabbi-oshaya» ∧ (f≤t ∧ r=0 ∧ s+f=t)

theorem difference (t f r s : Nat) (x : remainder «rabbi-oshaya» t f r s) : (r=s ↔ f=t) ∧ (s>r ↔ f<t) := by
  unfold remainder at *
  grind

theorem half (f r s : Nat) (x : remainder «rabbi-oshaya» (2*f) f r s) : s=f ∧ s-r=f ∧ (f=50 → s=50 ∧ r=0) := by
  unfold remainder at *
  grind

end Talmud.SubscriptionRemainder
