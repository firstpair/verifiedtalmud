import VerifiedTalmud.Catalog

namespace Talmud.SecondDowry
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 6:6:3.
MODELING: Work in exact fractions of the original estate. After n allocations represent the remaining fraction by a numerator over ten to the nth power. With each new denominator the numerator multiplies by nine under Rabbi’s remainder rule. No currency rounding is introduced. -/

def numerator (p : Person) : Nat → Nat
  | 0 => 1
  | n+1 => if p = rabi then 9 * numerator p n else 0

theorem power (n : Nat) : numerator rabi n = 9^n := by
  induction n with
  | zero => simp [numerator]
  | succ n ih => simp [numerator, ih, Nat.pow_succ, Nat.mul_comm]

theorem decreases (n : Nat) :
    0 < numerator rabi (n+1) ∧ numerator rabi (n+1) < 10 * numerator rabi n := by
  have h : 0 < numerator rabi n := by
    rw [power]
    exact Nat.pow_pos (by decide)
  simp only [numerator,eq_self,ite_true]
  omega

theorem account (n : Nat) :
    (10^(n+1) - numerator rabi (n+1)) =
      10 * (10^n - numerator rabi n) + numerator rabi n := by
  have h : numerator rabi n ≤ 10^n := by
    rw [power]
    exact Nat.pow_le_pow_left (by decide) n
  rw [Nat.pow_succ]
  simp only [numerator,eq_self,ite_true]
  omega

theorem tenShares :
    3 * numerator rabi 10 > 10^10 ∧
    3 * (10^10 - numerator rabi 10) < 2 * 10^10 ∧
    3 * numerator rabi 11 < 10^11 := by
  rw [power,power]
  decide

end Talmud.SecondDowry
