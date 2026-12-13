import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:7:4. Rabbi Akiva agrees for houses. The passage asks whether a unified city’s square counts as a house.
MODEL: Limit the dispute to a public square and compare accepting or rejecting the proposed assimilation without deciding it.
-/
namespace Talmud.SquareErubQuestion
open Catalog

def test (v : Person) (s u a : Prop) := v=«rabbi-akiva» ∧ (s ∧ ¬(u ∧ a))

theorem criterion (s u : Prop) :
    test «rabbi-akiva» s u False ∧ ¬test «rabbi-akiva» s u True ↔ s ∧ u := by
  simp [test] at * <;> grind

theorem boundary (s a : Prop) :
    (test «rabbi-akiva» s True a ↔ test «rabbi-akiva» s False a) ↔ (s → ¬a) := by
  simp [test] at * <;> grind

end Talmud.SquareErubQuestion
