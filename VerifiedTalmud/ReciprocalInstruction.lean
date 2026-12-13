import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:5:5. The two colleagues instruct one another. The passage uses Yasa’s purposeful question to infer who had advised on the tooth case.
MODEL: Represent Ammi’s role as the complement of his colleague’s. Make the suggested inference from a purposeful question explicit rather than automatic.
-/
namespace Talmud.ReciprocalInstruction
open Catalog

def test (v : Person) (ammiTooth yasaTooth relevant bridge : Prop) := v=«rabbi-ammi» ∧ (ammiTooth ↔ ¬yasaTooth) ∧ (relevant ∧ bridge → yasaTooth)

theorem criterion (a y r b : Prop) :
    test «rabbi-ammi» a y r b ∧ a ↔ a ∧ ¬y ∧ (¬r ∨ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (r b : Prop) :
    test «rabbi-ammi» False True r b ∧ test «rabbi-ammi» True False r b ↔ ¬r ∨ ¬b := by
  simp [test] at * <;> grind

end Talmud.ReciprocalInstruction
