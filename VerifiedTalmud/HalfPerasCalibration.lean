import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 83a:2. Rabbi Yehuda places half a peras below two eggs while Rabbi measures two eggs plus one twentieth.
MODEL: Use an integral scale with twenty units per egg. Leave the small deficiency unquantified, assuming only a positive amount.
-/
namespace Talmud.HalfPerasCalibration
open Catalog

def test (v : Person) (n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 0<n ∧ n<40 ∨ v=«rabi» ∧ n=41

theorem criterion (a b : Nat) (q : test «rabbi-yehudah-b-ilai» a) (h : test «rabi» b) :
    2≤b-a ∧ b-a=1+(40-a) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabi»] at * <;> grind

theorem boundary (a b : Nat) (q : test «rabbi-yehudah-b-ilai» a) (h : test «rabi» b) :
    a+b=80 ↔ a=39 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabi»] at * <;> grind

end Talmud.HalfPerasCalibration
