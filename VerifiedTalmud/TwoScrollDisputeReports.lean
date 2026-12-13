import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 7a:9. Rabbi Meir and Rabbi Yose locate the dispute over hand impurity in different scrolls.
MODEL: Record possible resolutions, leaving disputed status open. Variables represent impurity from Ecclesiastes and Song of Songs respectively.
-/
namespace Talmud.TwoScrollDisputeReports
open Catalog

def test (v : Person) (e s : Prop) := (v=«rabbi-meir» ∧ ¬e) ∨ (v=«rabbi-yose-b-chalafta» ∧ s)

theorem criterion (e s : Prop) :
    test «rabbi-meir» e s ∧ test «rabbi-yose-b-chalafta» e s ↔ ¬e ∧ s := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (e s : Prop) :
    (test «rabbi-meir» e s ↔ ¬test «rabbi-yose-b-chalafta» e s) ↔ (e ↔ s) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.TwoScrollDisputeReports
