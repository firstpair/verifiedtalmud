import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:1:13. Rabbi Yannai gives a criterion for removal based on customary falling without supplying every species classification.
MODEL: For two kinds let a and b mean customary falling and x and y removal obligations. Preserve uncertainty about the underlying species.
-/
namespace Talmud.SeasonalFallCriterion
open Catalog

def test (v : Person) (a b x y : Prop) := v=«rabbi-yannai» ∧ (((a ↔ x) ∧ (b ↔ y)))

theorem criterion (a b x y : Prop) (q : test «rabbi-yannai» a b x y) :
    (¬(x ↔ y) ↔ ¬(a ↔ b)) ∧ (x → ¬y → ¬b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-yannai» a b True True ∨ test «rabbi-yannai» a b False False ↔ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.SeasonalFallCriterion
