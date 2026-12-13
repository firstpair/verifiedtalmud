import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:3:3. Rabbi Zeira’s report of reader eligibility faces Rabbi Yose bar Hanina’s restriction on teaching.
MODEL: Test the explicit self-learning answer against a rule barring instruction by a master. Allow no inference that all learners were taught that way.
-/
namespace Talmud.ReaderQualificationGap
open Catalog

def test (v : Person) (m l s : Prop) := v=«rav-zera» ∧ l ∧ (m ∨ s) ∨ v=«rabbi-yose-b-chanina» ∧ ¬m

theorem criterion (m l s : Prop) :
    test «rav-zera» m l s ∧ test «rabbi-yose-b-chanina» m l s ↔ l ∧ s ∧ ¬m := by
  simp [test,«rav-zera»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (m l : Prop) :
    test «rav-zera» m l False → ¬test «rabbi-yose-b-chanina» m l False := by
  simp [test,«rav-zera»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.ReaderQualificationGap
