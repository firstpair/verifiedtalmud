import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 78a:2-3. Rabbi Yohanan relates the collective and final-participant rulings to different readings of the verse.
MODEL: In the cited ten-participant case compare counts of liable persons, distinguishing a strict sequence from a simultaneous event. Only the alternative reading counts a final contribution in sequence.
-/
namespace Talmud.SequentialResponsibility
open Catalog

def test (v : Person) (s q : Prop) (n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (((s ∧ q ∧ n=1) ∨ (¬(s ∧ q) ∧ n=0)))

theorem criterion (s q : Prop) (n : Nat) (h : test «rabbi-yochanan-b-napacha» s q n) :
    n≤1 ∧ (10-n=9 ↔ s ∧ q) := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (n : Nat) :
    test «rabbi-yochanan-b-napacha» s True n ∧ test «rabbi-yochanan-b-napacha» s False n ↔ ¬s ∧ n=0 := by
  simp [test] at * <;> grind

end Talmud.SequentialResponsibility
