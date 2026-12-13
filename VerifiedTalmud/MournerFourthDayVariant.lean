import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:5:11. Rabbi Yehoshua ben Levi restricts Rabbi Shimon’s extension to those outside the family headship.
MODEL: Use the bracketed fourth day rather than the variant sixth. Compare the ordinary rule with the qualified extension on days two through four alone, recording completion with the household.
-/
namespace Talmud.MournerFourthDayVariant
open Catalog

def test (v w : Person) (e h : Prop) (d : Nat) := v=«shimon-bar-yochai» ∧ w=«rabbi-yehoshua-b-levi» ∧ (2≤d ∧ d≤4 ∧ (¬h ∨ ¬e) ∧ (d<4 ∨ e))

theorem criterion (d : Nat) (h : Prop) :
    test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» True h d ∧ ¬test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» False h d ↔ d=4 ∧ ¬h := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (d : Nat) (h : Prop) (q : test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» False h d) :
    test «shimon-bar-yochai» «rabbi-yehoshua-b-levi» True h (d+1) ↔ ¬h := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.MournerFourthDayVariant
