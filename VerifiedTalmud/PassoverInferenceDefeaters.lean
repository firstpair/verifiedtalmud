import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:1:2. Hillel’s public-offering comparison, argument from severity and verbal analogy each receive a separate objection.
MODEL: Hold the three positive parallels fixed. Let f flag the fixed-number objection, s the holiness objection and r a received verbal analogy allowed against the self-derivation objection. Test survival of an argument only.
-/
namespace Talmud.PassoverInferenceDefeaters
open Catalog

def test (v : Person) (f s r : Prop) := v=«hillel» ∧ (¬f ∨ ¬s ∨ r)

theorem criterion (f s r : Prop) :
    ¬test «hillel» f s r ↔ f ∧ s ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (f s : Prop) :
    test «hillel» f s True ∧ ¬test «hillel» f s False ↔ f ∧ s := by
  simp [test] at * <;> grind

end Talmud.PassoverInferenceDefeaters
