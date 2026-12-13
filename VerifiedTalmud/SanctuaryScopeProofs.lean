import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 1:2:7. Yehuda argues from separate treatment of sanctuary impurity and Shimon from the sanctuary wording itself.
MODEL: Compare the two stated grounds for narrowing the domain, leaving the subsequent transgression clause aside. No full atonement test.
-/
namespace Talmud.SanctuaryScopeProofs
open Catalog

def test (v : Person) (sacred distinct localText : Prop) := sacred ∧ (v=«rabbi-yehudah-b-ilai» ∧ distinct ∨ v=«shimon-bar-yochai» ∧ localText)

theorem criterion (s d l : Prop) :
    (test «rabbi-yehudah-b-ilai» s d l ↔ test «shimon-bar-yochai» s d l) ↔ (s → (d ↔ l)) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s d l : Prop) :
    test «rabbi-yehudah-b-ilai» s d l ∧ ¬test «shimon-bar-yochai» s d l ↔ s ∧ d ∧ ¬l := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SanctuaryScopeProofs
