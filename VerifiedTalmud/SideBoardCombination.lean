import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 17b:11-13. Rabbi Meir’s combination of boards is reconciled with Rav’s shorter central measure by treating the boards as lateral.
MODEL: Take six handbreadths per cubit and widths of at least four each. Require neither board to reach the four-cubit side measure alone. Test whether joining them reaches it.
-/
namespace Talmud.SideBoardCombination
open Catalog

def test (v w : Person) (x y : Nat) := v=«rabbi-meir» ∧ w=«rav» ∧ (4≤x ∧ 4≤y ∧ x<24 ∧ y<24 ∧ 24≤x+y)

theorem criterion (x y : Nat) (h : test «rabbi-meir» «rav» x y) :
    (12≤x ∨ 12≤y) ∧ 0<24-x ∧ 24-x≤y := by
  simp [test,«rabbi-meir»,«rav»] at * <;> omega

theorem boundary (x y : Nat) (h : test «rabbi-meir» «rav» x y) :
    (¬test «rabbi-meir» «rav» (x-1) y ↔ x=4 ∨ x+y=24) := by
  simp [test,«rabbi-meir»,«rav»] at * <;> omega

end Talmud.SideBoardCombination
