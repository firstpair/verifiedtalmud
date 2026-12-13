import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 69a:12-15. The discussion tests whether a third prohibition can coexist with the grounds recognized by Rabbi Meir or Rabbi Yehuda.
MODEL: Track only forbidden fat and emergence. Leave the disputed parenthetical blood language unconstrained. The two tracked grounds are both needed for a count of three.
-/
namespace Talmud.ThreeProhibitionObstacle
open Catalog

def test (v : Person) (f e : Prop) := v=«rabbi-meir» ∧ f ∧ ¬e ∨ v=«rabbi-yehudah-b-ilai» ∧ e ∧ ¬f

theorem criterion (f e : Prop) :
    test «rabbi-meir» f e ∨ test «rabbi-yehudah-b-ilai» f e ↔ (f ↔ ¬e) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f e : Prop) (q : test «rabbi-meir» f e ∨ test «rabbi-yehudah-b-ilai» f e) (b : Prop) :
    ¬(f ∧ e ∧ b) ∧ (test «rabbi-meir» e f ∨ test «rabbi-yehudah-b-ilai» e f) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.ThreeProhibitionObstacle
