import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 68a:9. Rabbi Yose uses fitness of offspring. Rabban Shimon ben Gamliel compares a widow to a daughter.
MODEL: Test whether each proposed indicator supports eligibility in its stated case. The two indicators are independent inputs, without asserting which combinations occur.
-/
namespace Talmud.DescendantTests
open Catalog

def test (v : Person) (offspringUnfit daughterEligible eligible : Prop) := (v=«rabbi-yose-b-chalafta» ∧ (eligible ↔ ¬offspringUnfit)) ∨ (v=«rabban-shimon-b-gamliel-(ii)» ∧ (eligible ↔ daughterEligible))

theorem criterion (o d a b : Prop) (h : test «rabbi-yose-b-chalafta» o d a) (k : test «rabban-shimon-b-gamliel-(ii)» o d b) :
    (a ↔ b) ↔ (d ↔ ¬o) := by
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (o d a b : Prop) (h : test «rabbi-yose-b-chalafta» o d a) (k : test «rabban-shimon-b-gamliel-(ii)» o d b) :
    (a ∧ ¬b) ↔ ¬o ∧ ¬d := by
  simp [test,«rabbi-yose-b-chalafta»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.DescendantTests
