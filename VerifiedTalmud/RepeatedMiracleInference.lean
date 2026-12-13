import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 7b:8. Rabbi Zeira declines Rabbah’s renewed invitation because a miracle cannot be assumed every time.
MODEL: A first rescue is observed. Compare an added repeatability premise with leaving the next occasion open. This is a test of inference rather than prediction.
-/
namespace Talmud.RepeatedMiracleInference
open Catalog

def test (v w : Person) (r x y : Prop) := v=«rabbah-b-nachmani» ∧ w=«rav-zera» ∧ (x ∧ (r → (x → y)))

theorem criterion (x y : Prop) :
    test «rabbah-b-nachmani» «rav-zera» False x y ∧ ¬test «rabbah-b-nachmani» «rav-zera» True x y ↔ x ∧ ¬y := by
  simp [test,«rabbah-b-nachmani»,«rav-zera»] at * <;> grind

theorem boundary (r x : Prop) :
    test «rabbah-b-nachmani» «rav-zera» r x True ∧ test «rabbah-b-nachmani» «rav-zera» r x False ↔ x ∧ ¬r := by
  simp [test,«rabbah-b-nachmani»,«rav-zera»] at * <;> grind

end Talmud.RepeatedMiracleInference
