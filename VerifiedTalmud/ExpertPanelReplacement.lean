import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 36b:16. Yose insists on an expert despite a large assembly, against the preceding three-member route for obvious defects.
MODEL: Compare meeting a numerical lay quorum with having expert authorization. Treat the expert separately from the lay count.
-/
namespace Talmud.ExpertPanelReplacement
open Catalog

def test (v : Person) (expertRule approved : Prop) (lay : Nat) := v=«rabbi-yose-b-chalafta» ∧ (expertRule ∧ approved ∨ ¬expertRule ∧ 3≤lay)

theorem criterion (a : Prop) (l : Nat) :
    test «rabbi-yose-b-chalafta» False a l ∧ ¬test «rabbi-yose-b-chalafta» True a l ↔ 3≤l ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) (l : Nat) :
    test «rabbi-yose-b-chalafta» True a l ∧ ¬test «rabbi-yose-b-chalafta» False a l ↔ a ∧ l<3 := by
  simp [test] at * <;> grind

end Talmud.ExpertPanelReplacement
