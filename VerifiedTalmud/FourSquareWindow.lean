import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:12:5. The passage lists a four by four opening used as a seat for attendants as liable for a mezuzah.
MODEL: Take four in each dimension as a sufficient rectangular threshold under the specified use, not a comprehensive test of every opening. Leave units unspecified.
-/
namespace Talmud.FourSquareWindow
open Catalog

def test (x y : Nat) := 4≤x ∧ 4≤y

theorem criterion (x y : Nat) (h : x+y=8) :
    test x y ↔ x=4 ∧ y=4 := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) :
    test (x+k) (y+k) ↔ 4-x≤k ∧ 4-y≤k := by
  simp [test] at * <;> grind

end Talmud.FourSquareWindow
