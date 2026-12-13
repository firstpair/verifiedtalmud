import VerifiedTalmud.Catalog
import VerifiedTalmud.SecondDowry

/-!
SOURCE: Nedarim 39b:16. Aha bar Hanina answers the sixty-visitor objection by analogy to Rabbi's declining tenths (39b:17).
MODEL: Exact numerators over powers of sixty, counting only visits qualifying under the passage. An arithmetic analogy, without empirical or medical claims.
-/
namespace Talmud.SixtiethRemainder
open Catalog

def leftUnits : Nat → Nat
  | 0 => 1
  | n+1 => 59 * leftUnits n

theorem formula (n : Nat) : leftUnits n = 59^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [leftUnits,ih,Nat.pow_succ,Nat.mul_comm]

theorem neitherExhausted (n : Nat) :
    0 < leftUnits n ∧ 0 < SecondDowry.numerator «rabi» n := by
  rw [formula,SecondDowry.power]
  exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩

theorem conservation (n : Nat) :
    60^(n+1) - leftUnits (n+1) = 60*(60^n - leftUnits n) + leftUnits n := by
  have h : leftUnits n ≤ 60^n := by
    rw [formula]; exact Nat.pow_le_pow_left (by decide) n
  rw [Nat.pow_succ,leftUnits]
  omega

theorem comparison :
    60^60 * SecondDowry.numerator «rabi» 10 < 10^10 * leftUnits 60 ∧
    8 * leftUnits 60 < 3 * 60^60 ∧ 60^60 < 3 * leftUnits 60 := by
  rw [SecondDowry.power,formula]
  decide

end Talmud.SixtiethRemainder
