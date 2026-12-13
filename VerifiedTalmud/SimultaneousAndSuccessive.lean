import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 101a:7. Rabbi Hama bar Hanina describes the two Sabbath acts in succession while Rabbi Yohanan describes them together.
MODEL: Use discrete start times x and y, taking the successive description as strict priority and the simultaneous description as equal starts. Compare the descriptions alone.
-/
namespace Talmud.SimultaneousAndSuccessive
open Catalog

def test (v : Person) (x y : Nat) := v=«rabbi-hama-b-r-hanina» ∧ x<y ∨ v=«rabbi-yochanan-b-napacha» ∧ x=y

theorem criterion (x y : Nat) :
    (test «rabbi-hama-b-r-hanina» x y ∨ test «rabbi-yochanan-b-napacha» x y) ↔ x≤y := by
  simp [test,«rabbi-hama-b-r-hanina»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (x y d : Nat) (q : test «rabbi-hama-b-r-hanina» x y) :
    test «rabbi-yochanan-b-napacha» (x+d) y ↔ d=y-x := by
  simp [test,«rabbi-hama-b-r-hanina»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SimultaneousAndSuccessive
