import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 9:6:2. Jonathan's statement that the fifth becomes principal follows the clarification of the stopping condition in 9:6:1. The name is indexed as written without deciding the speaker's generation.
MODEL: Assume all fresh oaths, testimony and sacrificial conditions. Use exact successive portions by scaling the initial amount. The integer divisor is a parameter, not a choice between conventions for the fifth.
-/
namespace Talmud.SuccessiveFifths
open Catalog

def nextPrincipal (v : Person) (k n : Nat) :=
  if v = «rabbi-yonatan» then n / k else n

def after (v : Person) (k n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => nextPrincipal v k (after v k n i)

theorem formula (k n i : Nat) : after «rabbi-yonatan» k n i = n / k^i := by
  induction i with
  | zero => simp [after]
  | succ i ih =>
    simp [after,nextPrincipal,ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem threshold (k n i u : Nat) (hk : 0 < k) :
    u ≤ after «rabbi-yonatan» k n i ↔ u*k^i ≤ n := by
  rw [formula, Nat.le_div_iff_mul_le (Nat.pow_pos hk)]

theorem stopWindow (k n i u : Nat) (hk : 0 < k) :
    (u ≤ after «rabbi-yonatan» k n i ∧ after «rabbi-yonatan» k n (i+1) < u) ↔
    u*k^i ≤ n ∧ n < u*k^(i+1) := by
  rw [threshold _ _ _ _ hk, ← Nat.not_le, threshold _ _ _ _ hk, Nat.not_le]

end Talmud.SuccessiveFifths
