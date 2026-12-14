import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 45b:3-5. Rav Pappa’s exclusion by a pronoun encounters a parallel verse, and Rav Ashi turns to acceptance itself.
MODEL: Compare a pronoun-based inference to one requiring the particular acceptance context. Encode exclusion by this reasoning alone, without deciding the parallel case independently.
-/
namespace Talmud.AcceptancePronounChallenge
open Catalog

def test (v : Person) (p a : Prop) := v=«rav-pappa» ∧ p ∨ v=«rav-ashi» ∧ a

theorem criterion (p a : Prop) :
    test «rav-pappa» p a ∧ ¬test «rav-ashi» p a ↔ p ∧ ¬a := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (p a : Prop) (q : test «rav-pappa» p a) (h : test «rav-ashi» p a) :
    test «rav-pappa» p False ∧ test «rav-ashi» False a ∧ ¬test «rav-ashi» p False := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.AcceptancePronounChallenge
