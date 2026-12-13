import VerifiedTalmud.Catalog

namespace Talmud.ReaderAnalogy
open Catalog
set_option autoImplicit false

def readers (a b c : Nat) := (a=3 ∧ b=5 ∧ c=7)

theorem balance (a b c : Nat) (x : readers a b c) : a+c=2*b ∧ b-a=c-b ∧ a+b+c=15 := by
  unfold readers at *
  grind

theorem allocation (a b c n : Nat) (x : readers a b c) : (a≤n ∧ b≤n ∧ c≤n ↔ 7≤n) ∧ (n=5 → n+n+n=a+b+c ∧ n<c) := by
  unfold readers at *
  grind

end Talmud.ReaderAnalogy
