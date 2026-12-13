import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 113b:13-14. Rabbi Ami and Rabbi Asi differ about cooking while the reply gives them common ground on eating.
MODEL: Index the two reports without assigning the positive side. Use one shared negative answer for eating and opposite cooking answers.
-/
namespace Talmud.CookingAndEatingSplit
open Catalog

def test (v w : Person) (a b c d : Prop) := v=«rabbi-ammi» ∧ w=«rabbi-assi» ∧ ((a ↔ ¬b) ∧ ¬c ∧ ¬d)

theorem criterion (a b c d : Prop) (h : test «rabbi-ammi» «rabbi-assi» a b c d) :
    (a ↔ ¬c) ↔ (b ↔ d) := by
  simp [test,«rabbi-ammi»,«rabbi-assi»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rabbi-ammi» «rabbi-assi» a b c d) :
    ¬((a ↔ c) ∧ (b ↔ d)) ∧ test «rabbi-ammi» «rabbi-assi» b a d c := by
  simp [test,«rabbi-ammi»,«rabbi-assi»] at * <;> grind

end Talmud.CookingAndEatingSplit
