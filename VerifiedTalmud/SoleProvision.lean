import VerifiedTalmud.Catalog

namespace Talmud.SoleProvision
open Catalog
set_option autoImplicit false

def affliction (p : Person) (n b : Nat) := p=«rabbi-yose-b-chalafta» ∧ (b≤n ∧ n=b)

theorem supply (n b k : Nat) (x : affliction «rabbi-yose-b-chalafta» n b) : affliction «rabbi-yose-b-chalafta» (n+k) b ↔ k=0 := by
  unfold affliction at *
  grind

theorem expansion (n b k : Nat) (x : affliction «rabbi-yose-b-chalafta» n b) : affliction «rabbi-yose-b-chalafta» (n+k) (b+k) ∧ ¬affliction «rabbi-yose-b-chalafta» (n+k+1) (b+k) := by
  unfold affliction at *
  grind

end Talmud.SoleProvision
