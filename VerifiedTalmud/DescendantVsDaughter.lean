import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:5:5. Rabbi Yose uses disqualification of offspring and Rabban Shimon ben Gamliel tests eligibility of the daughter.
MODEL: Compare the opening formulations alone using a positive flag for permission regarding the daughter. Leave later parenthetical variants and objections open.
-/
namespace Talmud.DescendantVsDaughter
open Catalog

def test (v : Person) (d p : Prop) := v=«rabbi-yose-b-chalafta» ∧ d ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ ¬p

theorem criterion (d p : Prop) :
    test «rabbi-yose-b-chalafta» d p ∧ ¬test «rabban-shimon-b-gamliel-(ii)» d p ↔ d ∧ p := by
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (d p : Prop) :
    (test «rabbi-yose-b-chalafta» d p ↔ test «rabban-shimon-b-gamliel-(ii)» d p) ↔ (d ↔ ¬p) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.DescendantVsDaughter
