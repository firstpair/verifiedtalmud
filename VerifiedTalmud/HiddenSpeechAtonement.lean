import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 16a:18-19. Rabbi Yehoshua ben Levi’s reported lack of an offering remedy for malicious speech accompanies the alternative of incense.
MODEL: Test a private case where the incense explanation applies. Distinguish a denial of offering atonement from a denial of every alternative.
-/
namespace Talmud.HiddenSpeechAtonement
open Catalog

def test (v : Person) (offering incense alternative : Prop) := v=«rabbi-yehoshua-b-levi» ∧ ¬offering ∧ (incense → alternative)

theorem criterion (o i a : Prop) :
    test «rabbi-yehoshua-b-levi» o i a ∧ ¬a ↔ ¬o ∧ ¬a ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (o i : Prop) :
    test «rabbi-yehoshua-b-levi» o i True ∧ ¬test «rabbi-yehoshua-b-levi» o i False ↔ ¬o ∧ i := by
  simp [test] at * <;> grind

end Talmud.HiddenSpeechAtonement
