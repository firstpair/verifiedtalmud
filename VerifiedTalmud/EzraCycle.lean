import VerifiedTalmud.Catalog

namespace Talmud.EzraCycle
open Catalog
set_option autoImplicit false

def before (p : Person) (l f s r : Nat) := p=«ezra» ∧ (l<f ∧ s<r)

theorem sharedDelay (l f s r k : Nat) (x : before «ezra» l f s r) : before «ezra» (l+k) f (s+k) r ↔ k<f-l ∧ k<r-s := by
  unfold before at *
  grind

theorem lastDay (l f s r : Nat) (x : before «ezra» l f s r) : ¬ before «ezra» (l+1) f (s+1) r ↔ f=l+1 ∨ r=s+1 := by
  unfold before at *
  grind

end Talmud.EzraCycle
