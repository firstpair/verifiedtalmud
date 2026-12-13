import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:9. Rabbi Akiva rejects the two explanations for his reaction and offers a third concerning recitation of Shema.
MODEL: Let s and c mark the two suggestions. Model his own explanation by the occasion o together with undivided attention a. The account denies both suggestions. No general account of suffering is proposed.
-/
namespace Talmud.AkivaThirdExplanation
open Catalog

def test (v : Person) (s c o a : Prop) := v=«rabbi-akiva» ∧ (¬s ∧ ¬c ∧ (s ∨ c ∨ o ∧ a))

theorem criterion (s c o a : Prop) (q : test «rabbi-akiva» s c o a) :
    o ∧ a ∧ ¬(s ∨ c) := by
  simp [test] at * <;> grind

theorem boundary (s c : Prop) :
    ¬test «rabbi-akiva» s c True False ∧ ¬test «rabbi-akiva» s c False True := by
  simp [test] at * <;> grind

end Talmud.AkivaThirdExplanation
