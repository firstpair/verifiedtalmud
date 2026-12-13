import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77a:8-9. Rabbi Meir allows a claim of unexpected inability despite prior agreement, while the Sages recognize narrower exceptions.
MODEL: Compare rejection of prior acceptance as a bar, in the listed cases only. Treat the boils exception separately and distinguish acceptance of the deceased tanner from acceptance of his brother.
-/
namespace Talmud.AcceptancePersonalLimit
open Catalog

def test (v : Person) (m s b : Prop) := v=«rabbi-meir» ∧ (m ∨ ¬s ∨ b)

theorem criterion (s b : Prop) :
    test «rabbi-meir» True s b ∧ ¬test «rabbi-meir» False s b ↔ s ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (m b : Prop) :
    test «rabbi-meir» m False b ∧ ¬test «rabbi-meir» m True b ↔ ¬m ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.AcceptancePersonalLimit
