import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 54b:4-5. The Passover eve objection exceeds forty-eight under either count.
MODEL: Use the supplied daily twenty-one plus nine for Sabbath and eighteen for the first two shifts. Rabbi Yehuda counts three for the last shift against nine. The proposed annual restriction remains under challenge.
-/
namespace Talmud.ThirdShiftBlastExcess
open Catalog

def test (v : Person) (d n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (n=d+9+18+3)

theorem criterion (d n : Nat) (h : test «rabbi-yehudah-b-ilai» d n) :
    (n≤48 ∧ 48<d+9+18+9 ↔ 13≤d ∧ d≤18) := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (h : test «rabbi-yehudah-b-ilai» 21 n) :
    48<n ∧ 57-n=2*(n-48) := by
  simp [test] at * <;> grind

end Talmud.ThirdShiftBlastExcess
