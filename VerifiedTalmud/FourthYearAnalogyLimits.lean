import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:2:14. The analogy reported in Rabbi Elazar’s name before Rabbi Zeira is challenged by retained obligations.
MODEL: Compare absence of all fourth-year rules with absence of the added fifth and removal alone. The flags record those two duties and an independently retained duty. Do not equate Syria with the Sabbatical year.
-/
namespace Talmud.FourthYearAnalogyLimits
open Catalog

def test (v w : Person) (b f r o : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rav-zera» ∧ (¬f ∧ ¬r ∧ (b → ¬o))

theorem criterion (f r o : Prop) :
    test «rabbi-elazar-b-pedat» «rav-zera» False f r o ∧ ¬test «rabbi-elazar-b-pedat» «rav-zera» True f r o ↔ ¬f ∧ ¬r ∧ o := by
  simp [test,«rabbi-elazar-b-pedat»,«rav-zera»] at * <;> grind

theorem boundary (b f r o : Prop) (q : test «rabbi-elazar-b-pedat» «rav-zera» b f r o) (h : o) :
    ¬b ∧ test «rabbi-elazar-b-pedat» «rav-zera» True f r False := by
  simp [test,«rabbi-elazar-b-pedat»,«rav-zera»] at * <;> grind

end Talmud.FourthYearAnalogyLimits
