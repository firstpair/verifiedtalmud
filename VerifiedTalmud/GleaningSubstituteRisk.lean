import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 5:2:6. Rabbi Yonah revisits the two-ear declaration after the objection about a gleaning ear as tithe reserve.
MODEL: Assume the selected ear needs provision unless itself gleanings, and the other can provide it if not gleanings. Compare selection orders without claiming either ear’s status known.
-/
namespace Talmud.GleaningSubstituteRisk
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-yonah» ∧ (a ∨ ¬b)

theorem criterion (a b : Prop) :
    test «rabbi-yonah» a b ∧ test «rabbi-yonah» b a ↔ (a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    ¬test «rabbi-yonah» a b ↔ test «rabbi-yonah» b a ∧ b ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.GleaningSubstituteRisk
