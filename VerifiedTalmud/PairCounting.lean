import VerifiedTalmud.Catalog

namespace Talmud.PairCounting
open Catalog
set_option autoImplicit false

/-! DISPUTE deliberate grouping. Compare first marked block only.
Extend pairs and hundreds to arbitrary positive block widths. -/
def group (size n : Nat) := 9*size < n ∧ n ≤ 10*size
def reading (speaker : Person) (size n : Nat) :=
  speaker = «rav-mari» ∧ group size n

theorem overlap (s : Nat) : reading «rav-mari» s 10 ↔ s = 1 := by
  simp [reading,group]
  omega

theorem shift (s : Nat) (h : 1 < s) (n : Nat) (k : reading «rav-mari» s n) :
    10 < n ∧ n-10 ≤ 10*(s-1) := by
  unfold reading group at k
  omega

theorem last_member (s : Nat) (h : 0 < s) :
    reading «rav-mari» s (10*s) ∧ ¬reading «rav-mari» s (10*s+1) := by
  simp [reading,group]
  omega

end Talmud.PairCounting
