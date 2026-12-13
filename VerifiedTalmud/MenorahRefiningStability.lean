import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 4:4:7. The lampstand made by Moses remained a denar overweight through eighty firings.
MODEL: Use a nonincreasing weight trajectory. The inference concerns intermediate losses and does not predict later trials.
-/
namespace Talmud.MenorahRefiningStability
open Catalog

def test (v : Person) (w : Nat → Nat) (t : Nat) := v=«moses» ∧ w 0=t+1 ∧ w 80=w 0 ∧ ∀ i j, i≤j → w j≤w i

theorem criterion (w : Nat → Nat) (t i : Nat) (h : test «moses» w t) (k : i≤80) :
    w i=t+1 := by
  obtain ⟨_,a,b,c⟩ := h
  have x := c 0 i (Nat.zero_le _)
  have y := c i 80 k
  omega

theorem boundary (w : Nat → Nat) (t i j : Nat) (h : test «moses» w t) (p : i≤80) (q : j≤80) :
    w i=w j ∧ t<w j := by
  rw [criterion w t i h p,criterion w t j h q]
  omega

end Talmud.MenorahRefiningStability
