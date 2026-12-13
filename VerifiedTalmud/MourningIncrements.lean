import VerifiedTalmud.Catalog

namespace Talmud.MourningIncrements
open Catalog
set_option autoImplicit false

def cups (a m t : Nat) := (a≤3 ∧ m=2+5+3 ∧ t=m+a)

theorem excess (a m t : Nat) (x : cups a m t) : 10≤t ∧ t≤13 ∧ (t=13 ↔ a=3) := by
  unfold cups at *
  grind

theorem restore (a m t k : Nat) (x : cups a m t) : t-k=m ↔ k=a := by
  unfold cups at *
  grind

end Talmud.MourningIncrements
