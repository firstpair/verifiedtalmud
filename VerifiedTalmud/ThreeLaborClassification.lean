import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 102b:6-8. Rav and Shmuel assign the same three cases to different categories of labor.
MODEL: Use a building flag for each action in order with finishing as the alternative. Compare also the hypothetical split assigning the last alone to finishing.
-/
namespace Talmud.ThreeLaborClassification
open Catalog

def test (v : Person) (c h n : Prop) := v=«rav» ∧ c ∧ h ∧ n ∨ v=«shmuel-(amora)» ∧ ¬c ∧ ¬h ∧ ¬n

theorem criterion (c h n : Prop) (q : test «rav» c h n) :
    test «shmuel-(amora)» (¬c) (¬h) (¬n) ∧ ¬test «shmuel-(amora)» c h (¬n) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c h : Prop) :
    ¬test «rav» c h False ∧ ¬test «shmuel-(amora)» c h False ↔ c ∨ h := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ThreeLaborClassification
