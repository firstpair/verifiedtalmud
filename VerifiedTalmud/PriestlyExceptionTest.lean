import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 56b:11. Rabbi Zeira distinguishes ordinary coercion from the special priestly case in his objection.
MODEL: Track the permission inferred from coercion and its exception, with no inference to any independent penalty.
-/
namespace Talmud.PriestlyExceptionTest
open Catalog

def test (v : Person) (f c : Prop) := v=«rav-zera» ∧ (f ∧ ¬c)

theorem criterion (f c : Prop) :
    ¬test «rav-zera» f c ∧ test «rav-zera» f False ↔ f ∧ c := by
  simp [test] at * <;> grind

theorem boundary (f c : Prop) :
    (test «rav-zera» True c ↔ test «rav-zera» False c) ∧ (test «rav-zera» f True ↔ test «rav-zera» f False) ↔ c ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.PriestlyExceptionTest
