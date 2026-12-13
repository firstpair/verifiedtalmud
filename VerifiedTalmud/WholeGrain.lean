import VerifiedTalmud.Catalog

namespace Talmud.WholeGrain
open Catalog

/- SOURCE: Jerusalem Makkot 3:2:1. Untithed produce and Shimon's
whole-kernel rejoinder. MODELING: Integral units, positive olive size.
Use the bracketed ant reading. An exception for an intact item is
tested hypothetically, without ascribing acceptance to the Sages. -/

def anyAmount (p : Person) (n : Nat) := p = «shimon-bar-yochai» ∧ 0 < n
def ordinary (olive n : Nat) := olive ≤ n
def extended (olive n : Nat) (whole : Prop) := ordinary olive n ∨ (0 < n ∧ whole)

theorem exactGap (u n : Nat) :
    (anyAmount «shimon-bar-yochai» n ∧ ¬ ordinary u n) ↔ 0 < n ∧ n < u := by
  simp [anyAmount,ordinary]

theorem boundary (u : Nat) (pos : 0 < u) :
    (∀ n, anyAmount «shimon-bar-yochai» n ↔ ordinary u n) ↔ u = 1 := by
  simp only [anyAmount,ordinary,eq_self,true_and]
  constructor
  · intro h
    have := h 1
    omega
  · intro h n
    omega

theorem residual (u n : Nat) (whole : Prop) :
    (anyAmount «shimon-bar-yochai» n ∧ ¬ extended u n whole) ↔
      0 < n ∧ n < u ∧ ¬ whole := by
  unfold anyAmount extended ordinary
  grind

theorem analogyLimit (u : Nat) (h : 1 < u) :
    (∀ n, extended u n True ↔ anyAmount «shimon-bar-yochai» n) ∧
    ∃ n, anyAmount «shimon-bar-yochai» n ∧ ¬ extended u n False := by
  constructor
  · intro n
    simp only [extended,ordinary,anyAmount,eq_self,and_true,true_and]
    omega
  · exact ⟨1,(residual _ _ _).mpr ⟨by decide,h,id⟩⟩

end Talmud.WholeGrain
