import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 1:3:4. Rav treats one source as legally purified. Rabbi Yannai posits one source undergoing change.
MODEL: Compare the two descriptions for consistency. Rav’s formulation is silent here about change. Hold the period of purity fixed and test the additional hypothesis of actual change.
-/
namespace Talmud.PurityAndSources
open Catalog

def test (v : Person) (single lawful change : Prop) := v=«rav» ∧ single ∧ lawful ∨ v=«rabbi-yannai» ∧ single ∧ lawful ∧ change

theorem criterion (s l c : Prop) :
    test «rav» s l c ∧ ¬test «rabbi-yannai» s l c ↔ s ∧ l ∧ ¬c := by
  simp [test,«rav»,«rabbi-yannai»] at * <;> grind

theorem boundary (s l : Prop) :
    test «rav» s l False ↔ ∃ c : Prop, test «rabbi-yannai» s l c := by
  constructor
  · intro h
    exact ⟨True,by simp [test,«rav»,«rabbi-yannai»] at * <;> grind⟩
  · rintro ⟨c,k⟩
    simp [test,«rav»,«rabbi-yannai»] at * <;> grind

end Talmud.PurityAndSources
