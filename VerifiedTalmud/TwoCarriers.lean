import VerifiedTalmud.Catalog

namespace Talmud.TwoCarriers
open Catalog
set_option autoImplicit false

def liable (p : Person) (eachCapacity load : Nat) :=
  p ≠ «shimon-bar-yochai» ∧ eachCapacity < load ∧ load ≤ 2*eachCapacity

theorem split (c n : Nat) (q : Person) (first : q ≠ «shimon-bar-yochai») :
    (liable q c n ∧ ¬liable «shimon-bar-yochai» c n) ↔ n/2 + n%2 ≤ c ∧ c < n := by
  unfold liable at *
  grind

theorem boundary (c n : Nat) (q : Person) (first : q ≠ «shimon-bar-yochai») (h : liable q c n) :
    ¬liable q (c+1) n ↔ c+1=n := by
  unfold liable at *
  grind

end Talmud.TwoCarriers
