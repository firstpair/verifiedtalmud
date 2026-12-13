import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:3:12. Rabbi Zeira transmits Abba bar Jeremiah’s distinction between occasional and regular eating and sleeping.
MODEL: For a sequence consisting of eating and resting, check which steps require removal. The flags mark regular eating and regular sleep, followed by whether the tefillin are still worn at each step.
-/
namespace Talmud.TefillinMealRest
open Catalog

def test (v w : Person) (e s a b : Prop) := v=«rav-zera» ∧ w=«rebbi-abba-b-jeremiah» ∧ ((e → ¬a) ∧ (s → ¬b))

theorem criterion (e s : Prop) :
    test «rav-zera» «rebbi-abba-b-jeremiah» e s True False ∧ test «rav-zera» «rebbi-abba-b-jeremiah» e s False True ↔ test «rav-zera» «rebbi-abba-b-jeremiah» e s True True := by
  simp [test,«rav-zera»,«rebbi-abba-b-jeremiah»] at * <;> grind

theorem boundary (e s : Prop) :
    test «rav-zera» «rebbi-abba-b-jeremiah» e s True False ∧ ¬test «rav-zera» «rebbi-abba-b-jeremiah» e s False True ↔ ¬e ∧ s := by
  simp [test,«rav-zera»,«rebbi-abba-b-jeremiah»] at * <;> grind

end Talmud.TefillinMealRest
