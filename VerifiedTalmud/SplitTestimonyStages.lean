import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 86a:18-19. The passage contrasts Rabbi Akiva’s whole-matter principle with Rabbi Yohanan’s use of the Sages’ reading.
MODEL: For two required facts, let each pair of witnesses establish either, both or neither. Compare one complete pair against joint coverage by two pairs, abstracting from the sanction.
-/
namespace Talmud.SplitTestimonyStages
open Catalog

def test (v : Person) (a b c d : Prop) := v=«rabbi-akiva» ∧ (a ∧ b ∨ c ∧ d) ∨ v=«rabbi-yochanan-b-napacha» ∧ (a ∨ c) ∧ (b ∨ d)

theorem criterion (a b c d : Prop) :
    test «rabbi-yochanan-b-napacha» a b c d ∧ ¬test «rabbi-akiva» a b c d ↔ (a ∧ ¬b ∧ ¬c ∧ d ∨ ¬a ∧ b ∧ c ∧ ¬d) := by
  simp [test,«rabbi-akiva»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rabbi-akiva» a b c d) :
    test «rabbi-yochanan-b-napacha» a b c d ∧ (¬test «rabbi-akiva» a b False False → test «rabbi-akiva» False False c d) := by
  simp [test,«rabbi-akiva»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.SplitTestimonyStages
