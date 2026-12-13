import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 13b:4-8. The discussion of Rabbi Yishmael’s derivation progressively excludes non-prohibitions, inaction and remediable cases.
MODEL: Test the three filters as a reconstruction of the analogy to muzzling, without asserting that they exhaust substantive law.
-/
namespace Talmud.ProhibitionExclusionSequence
open Catalog

def test (v : Person) (n a r : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (n ∧ a ∧ ¬r)

theorem criterion (n a : Prop) :
    test «rabbi-yishmael-b-elisha» n a False ∧ ¬test «rabbi-yishmael-b-elisha» n a True ↔ n ∧ a := by
  simp [test] at * <;> grind

theorem boundary (n a r : Prop) :
    ¬test «rabbi-yishmael-b-elisha» n a r ∧ (n ∨ a) ∧ ¬r ↔ (n ↔ ¬a) ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.ProhibitionExclusionSequence
