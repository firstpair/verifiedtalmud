import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 11b:11. Rava leaves the animal versus offering wording unresolved for a bird.
MODEL: Compare two textual screens assuming every relevant animal is also an offering, but not conversely.
-/
namespace Talmud.AvianConsecrationQuestion
open Catalog

def test (v : Person) (a o z : Prop) := v=«rava» ∧ ((¬z ∧ a) ∨ (z ∧ o))

theorem criterion (a o : Prop) (q : a → o) :
    (test «rava» a o True ↔ test «rava» a o False) ↔ (o → a) := by
  simp [test] at * <;> grind

theorem boundary (a o z : Prop) (h : ¬a) (q : o) :
    test «rava» a o z ↔ ¬test «rava» a o (¬z) ∧ z := by
  simp [test] at * <;> grind

end Talmud.AvianConsecrationQuestion
