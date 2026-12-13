import VerifiedTalmud.Catalog

namespace Talmud.ReturnPayments
open Catalog
set_option autoImplicit false

def restore (a b r : Nat) := (a+b=r)

theorem balance (a b r : Nat) (x : restore a b r) : (a=r ↔ b=0) ∧ (b=r ↔ a=0) := by
  unfold restore at *
  grind

theorem change (a b r k : Nat) (x : restore a b r) (h : k≤a) : restore (a-k) (b+k) r ∧ (restore a (b+k) r ↔ k=0) := by
  unfold restore at *
  grind

end Talmud.ReturnPayments
