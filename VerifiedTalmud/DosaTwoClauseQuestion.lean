import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 140b:20-22. The question distinguishes disagreement on either part of Rabbi Dosa’s ruling from disagreement on both.
MODEL: Take a and b to mark disputed clauses. Apply the baraita’s double exclusion as the Gemara’s evidence against a single-clause interpretation. The name Dosa is left without a patronymic.
-/
namespace Talmud.DosaTwoClauseQuestion
open Catalog

def test (e a b : Prop) := (a ∨ b) ∧ (e → a) ∧ (e → b)

theorem criterion (a b : Prop) :
    test False a b ∧ ¬test True a b ↔ ¬(a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) (q : test False a b) :
    (test True a b ↔ (a ↔ b)) ∧ ¬test True (¬a) (¬b) := by
  simp [test] at * <;> grind

end Talmud.DosaTwoClauseQuestion
