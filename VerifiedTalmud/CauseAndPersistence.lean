import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:1:3. Yoḥanan contrasts the Sages’ cancellation with Eleazar’s persistence after a cause lapses.
MODEL: Test a once-triggered restriction in this dispute. Distinguish a live cause from an independently sufficient bar.
-/
namespace Talmud.CauseAndPersistence
open Catalog

def test (v : Person) (persistent cause independent : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (persistent ∨ cause ∨ independent)

theorem criterion (c i : Prop) :
    test «rabbi-yochanan-b-napacha» True c i ∧ ¬test «rabbi-yochanan-b-napacha» False c i ↔ ¬c ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (p i : Prop) :
    test «rabbi-yochanan-b-napacha» p True i ∧ ¬test «rabbi-yochanan-b-napacha» p False i ↔ ¬p ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.CauseAndPersistence
