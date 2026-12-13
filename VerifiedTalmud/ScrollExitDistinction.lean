import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 39b:8-9. Rabbi Yehoshua ben Levi and Samuel are reconciled by distinguishing the number of exits.
MODEL: Following the English reading, use readiness to return the scroll for another exit and actual exit for a single doorway, with readiness no later than departure.
-/
namespace Talmud.ScrollExitDistinction
open Catalog

def test (v : Person) (r d t : Nat) := r≤d ∧ (v=«rabbi-yehoshua-b-levi» ∧ r≤t ∨ v=«shmuel-(amora)» ∧ d≤t)

theorem criterion (r d t : Nat) :
    test «rabbi-yehoshua-b-levi» r d t ∧ ¬test «shmuel-(amora)» r d t ↔ r≤t ∧ t<d := by
  simp [test,«rabbi-yehoshua-b-levi»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r d t : Nat) (h : test «rabbi-yehoshua-b-levi» r d t) :
    test «shmuel-(amora)» r d t ↔ t-r≥d-r := by
  simp [test,«rabbi-yehoshua-b-levi»,«shmuel-(amora)»] at * <;> grind

end Talmud.ScrollExitDistinction
