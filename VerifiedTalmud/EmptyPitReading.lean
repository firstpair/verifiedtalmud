import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 3a:14. Rav Natan bar Manyumi transmits the distinction between no water and complete emptiness.
MODEL: Compare the narrow clause with an absolute reading excluding both snakes and scorpions. The narrow clause alone does not prove the positive narrative details.
-/
namespace Talmud.EmptyPitReading
open Catalog

def test (v : Person) (r a s c : Prop) := v=«rabbi-natan-b-manyumi» ∧ (¬a ∧ (r → ¬s ∧ ¬c))

theorem criterion (a s c : Prop) :
    test «rabbi-natan-b-manyumi» False a s c ∧ ¬test «rabbi-natan-b-manyumi» True a s c ↔ ¬a ∧ (s ∨ c) := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    test «rabbi-natan-b-manyumi» False a True c ∧ test «rabbi-natan-b-manyumi» False a False c ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.EmptyPitReading
