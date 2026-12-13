import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 74a:18-19. Rabban Shimon ben Gamliel permits the conditional payment to reach relatives after death while the first authority restricts the recipient.
MODEL: Use the two hundred zuz condition and compare separate complete tenders p to the husband and r to eligible relatives. Do not combine partial tenders or infer procedural timing.
-/
namespace Talmud.HeirsConditionComparison
open Catalog

def test (v : Person) (u : Prop) (p r : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (p=200 ∨ (u ∧ r=200))

theorem criterion (p r : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» True p r ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False p r ↔ p≠200 ∧ r=200 := by
  simp [test] at * <;> grind

theorem boundary (p r k : Nat) (q : ¬test «rabban-shimon-b-gamliel-(ii)» False p r) (a : r≤200) :
    test «rabban-shimon-b-gamliel-(ii)» True p (r+k) ↔ k=200-r := by
  simp [test] at * <;> omega

end Talmud.HeirsConditionComparison
