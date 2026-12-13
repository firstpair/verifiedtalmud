import VerifiedTalmud.Catalog
/-! 116b:9. Apply Rava’s reasoning only where the remaining partial claim cannot be met by the required oath. -/
namespace Talmud.HalfDebtOath
open Catalog

def paid (p : Person) (total admitted : Nat) := if p = «rava» then admitted + (total-admitted) else admitted
theorem full (n a : Nat) (h : a ≤ n) : paid «rava» n a = n := by simp [paid]; omega
theorem equalHalves (n a : Nat) (h : a ≤ n) : paid «rava» n a - a = a ↔ n = 2*a := by
  rw [full n a h]; omega
theorem hundred : paid «rava» 100 50 = 100 ∧ paid «rava» 100 50 - 50 = 50 := by decide

end Talmud.HalfDebtOath
