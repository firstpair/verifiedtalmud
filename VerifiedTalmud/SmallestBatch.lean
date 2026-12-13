import VerifiedTalmud.Catalog

namespace Talmud.SmallestBatch
open Catalog
set_option autoImplicit false

def batch (p : Person) (a b k : Nat) := p=«rav-zera» ∧ (k≤a ∧ k≤b)

theorem limiting (a b k : Nat) : batch «rav-zera» a b k ↔ k≤min a b := by
  unfold batch at *
  grind

theorem newDonor (a b c : Nat) (x : c<min a b) : ¬ batch «rav-zera» (min a b) c (min a b) ∧ batch «rav-zera» a b c ∧ batch «rav-zera» (min a b) c c := by
  unfold batch at *
  grind

end Talmud.SmallestBatch
