import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 2:1:2. Rabbi Yehuda’s objection to forms is proposed to explain why witnessing signatures might not suffice.
MODEL: Test adding a writing requirement to a signature requirement only where the concern about forms applies. The geographical challenge is left open.
-/
namespace Talmud.FormAndSignatureTest
open Catalog

def test (v : Person) (f s b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (s ∧ (f → b))

theorem criterion (s b : Prop) :
    test «rabbi-yehudah-b-ilai» False s b ∧ ¬test «rabbi-yehudah-b-ilai» True s b ↔ s ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (f b : Prop) :
    test «rabbi-yehudah-b-ilai» f True b ∧ ¬test «rabbi-yehudah-b-ilai» f False b ↔ ¬f ∨ b := by
  simp [test] at * <;> grind

end Talmud.FormAndSignatureTest
