import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 27b:10-13. Rav repeats a verse and Shmuel divides a verse when two readers must each read at least three out of five.
MODEL: Count reading units gained by a single repetition or a single division. Keep these mechanisms distinct even when they give identical reader totals.
-/
namespace Talmud.FiveVerseRepair
open Catalog

def test (v : Person) (a b r s : Nat) := 3≤a ∧ 3≤b ∧ a+b=5+r+s ∧ (v=«rav» ∧ r=1 ∧ s=0 ∨ v=«shmuel-(amora)» ∧ r=0 ∧ s=1)

theorem criterion (a b r s : Nat) (h : test «rav» a b r s ∨ test «shmuel-(amora)» a b r s) :
    a=3 ∧ b=3 ∧ r+s=1 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b : Nat) :
    (∃ r s : Nat, test «rav» a b r s) ∧ (∃ r s : Nat, test «shmuel-(amora)» a b r s) ↔ a=3 ∧ b=3 := by
  simp [test,«rav»,«shmuel-(amora)»] <;> grind

end Talmud.FiveVerseRepair
