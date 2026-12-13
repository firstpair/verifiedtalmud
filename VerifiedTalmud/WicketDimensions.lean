import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 56a:11. Rabbi Yose son of Rabbi Yehuda reports two wickets each eight cubits high. A proposed correction removes one listed use.
MODEL: Test the dimensions independently of the disputed purpose. Total height is an arithmetic check only.
-/
namespace Talmud.WicketDimensions
open Catalog

def test (v : Person) (left right : Nat) := v=«rabbi-yose-b-yehudah» ∧ left=8 ∧ right=8

theorem diagnose (a b : Nat) :
    test «rabbi-yose-b-yehudah» a b ↔ a+b=16 ∧ a=b := by
  simp [test] at * <;> omega

theorem imbalance (a b : Nat) (h : a+b=16) :
    ¬test «rabbi-yose-b-yehudah» a b ↔ min a b<8 ∧ 8<max a b := by
  simp [test] at * <;> omega

end Talmud.WicketDimensions
