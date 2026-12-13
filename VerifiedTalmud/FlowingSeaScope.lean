import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 109a:10. Rabbi Yose allows flowing seawater for ordinary purification but distinguishes three special requirements.
MODEL: Test a proposed substitution covering a set of uses, assuming ordinary immersion independently admissible. No general rule on bathing.
-/
namespace Talmud.FlowingSeaScope
open Catalog

def test (v : Person) (first second third : Prop) := v=«rabbi-yose-b-chalafta» ∧ ¬first ∧ ¬second ∧ ¬third

theorem criterion (a b c : Prop) :
    test «rabbi-yose-b-chalafta» a b c ↔ test «rabbi-yose-b-chalafta» a False False ∧ test «rabbi-yose-b-chalafta» False b False ∧ test «rabbi-yose-b-chalafta» False False c := by
  simp [test] at * <;> grind

theorem boundary (a b c : Prop) :
    test «rabbi-yose-b-chalafta» False b c ∧ ¬test «rabbi-yose-b-chalafta» a b c ↔ a ∧ ¬b ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.FlowingSeaScope
