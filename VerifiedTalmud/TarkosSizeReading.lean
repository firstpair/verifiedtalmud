import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:7:14. Yoḥanan and Ammi are reported as prohibiting and permitting movement. Yannai’s school distinguishes chair through three and ladder above.
MODEL: Test a proposed contextual reconciliation mapping chair to permission and ladder to prohibition. No original size assignment to either report is assumed.
-/
namespace Talmud.TarkosSizeReading
open Catalog

def test (v : Person) (size : Nat) := v=«rabbi-yochanan-b-napacha» ∧ 3<size ∨ v=«rabbi-ammi» ∧ size≤3

theorem criterion (x y : Nat) (_h : test «rabbi-yochanan-b-napacha» x) (_k : test «rabbi-ammi» y) :
    y<x ∧ ¬test «rabbi-yochanan-b-napacha» y ∧ ¬test «rabbi-ammi» x := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»] at * <;> grind

theorem boundary (x : Nat) :
    test «rabbi-ammi» x ∧ test «rabbi-yochanan-b-napacha» (x+1) ↔ x=3 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-ammi»] at * <;> grind

end Talmud.TarkosSizeReading
