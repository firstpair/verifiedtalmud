import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 12a:19. Rav Pappa and Rav Huna son of Rav Yehoshua contrast four on one side with any positive amount on each side.
MODEL: Lengths in whole handbreadths. Study the proposed reconciliation before the next objection.
-/
namespace Talmud.BilateralBoards
open Catalog

def test (v : Person) (partner : Person) (left right : Nat) := v=«rav-pappa» ∧ partner=«rav-huna-b-r-yehoshua» ∧ (4≤left ∨ 4≤right ∨ 0<left ∧ 0<right)

theorem criterion (l r : Nat) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» l r ∧ ¬test «rav-pappa» «rav-huna-b-r-yehoshua» (l+r) 0 ↔ 0<l ∧ 0<r ∧ l+r<4 := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (l r : Nat) (h : l+r=2) :
    test «rav-pappa» «rav-huna-b-r-yehoshua» l r ↔ l=1 ∧ r=1 := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.BilateralBoards
