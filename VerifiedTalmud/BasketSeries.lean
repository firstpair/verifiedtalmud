import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 7:6:2. Samuel objects that taking a tenth calls for a hundredth and so on. At 7:6:7 Zeira comments on the riddle of two ninths and a ninth of a ninth.
MODEL: The nth total counts 1/10 through 1/10^n with denominator 10^n. Verify the fraction 19/81 independently using the stated ten and nine. Do not repair the text's subsequent fig amounts.
-/
namespace Talmud.BasketSeries
open Catalog

def numerator (v : Person) : Nat → Nat
  | 0 => 0
  | n+1 => if v = «shmuel-(amora)» then 10 * numerator v n + 1 else 0

theorem exactRemainder (n : Nat) :
    9 * numerator «shmuel-(amora)» n + 1 = 10^n := by
  induction n with
  | zero => simp [numerator]
  | succ n ih =>
    simp only [numerator,eq_self,ite_true,Nat.pow_succ]
    omega

theorem incomplete (n : Nat) :
    9 * numerator «shmuel-(amora)» n < 10^n := by
  have h := exactRemainder n
  omega

theorem increase (n : Nat) :
    10 * numerator «shmuel-(amora)» n < numerator «shmuel-(amora)» (n+1) := by
  simp [numerator]

def supplement (v : Person) (kept extra : Nat) :=
  v = «rav-zera» ∧ 81 * extra = (2*9+1)*kept

theorem gross (k x : Nat) :
    supplement «rav-zera» k x ↔ 100*x = 19*(k+x) := by
  simp [supplement]
  omega

theorem hundred :
    ¬ ∃ x, supplement «rav-zera» 100 x := by
  rintro ⟨x,h⟩
  unfold supplement at h
  omega

end Talmud.BasketSeries
