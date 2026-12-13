import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:5:4. The proposed explanations for the tooth cases are expense and embarrassment at requesting another.
MODEL: Model return after loss as motivated by either stated concern, without assuming a person’s actual motives.
-/
namespace Talmud.ReplacementToothConcerns
open Catalog

def test (l e b : Prop) := l ∧ (e ∨ b)

theorem criterion (l e b : Prop) :
    test l e b ∧ ¬test l e False ↔ l ∧ b ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (l e b : Prop) :
    test l e b ∧ ¬test l False b ↔ l ∧ e ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.ReplacementToothConcerns
