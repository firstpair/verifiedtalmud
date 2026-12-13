import VerifiedTalmud.Catalog

namespace Talmud.PsalmCount
open Catalog
set_option autoImplicit false

def fits (p : Person) (included excluded : Nat) :=
  p = «rabbi-yehoshua-b-levi» ∧ included = 18 ∧ included + excluded = 19

theorem unique_size (n k : Nat) :
    fits «rabbi-yehoshua-b-levi» n k ↔ n = 18 ∧ k = 1 := by
  simp [fits]
  omega

def dropPsalm (p : Person) (i : Nat) := 1 ≤ i ∧ i ≤ 19 ∧ fits p ((i-1)+(19-i)) 1

theorem position (i : Nat) :
    dropPsalm «rabbi-yehoshua-b-levi» i ↔ 1 ≤ i ∧ i ≤ 19 := by
  unfold dropPsalm
  rw [unique_size]
  omega

end Talmud.PsalmCount
