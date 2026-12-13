import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 5:3:7. Rabban Shimon ben Gamliel uses a single skin where the initial definition of Baalbek garlic counts openings.
MODEL: Let o count holes surrounding the stem and s skins. Compare the diagnostic criteria only, assuming no unstated correlation between counts.
-/
namespace Talmud.BaalbekGarlicCriteria
open Catalog

def test (v : Person) (u : Prop) (o s : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((u ∧ s=1) ∨ (¬u ∧ o=1))

theorem criterion (o s : Nat) (a : 0<o) :
    test «rabban-shimon-b-gamliel-(ii)» True o s ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False o s ↔ s=1 ∧ 2≤o := by
  simp [test] at * <;> grind

theorem boundary (o s k : Nat) (q : test «rabban-shimon-b-gamliel-(ii)» True o s) :
    (test «rabban-shimon-b-gamliel-(ii)» True (o+k) s ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False (o+k) s) ↔ o+k≠1 := by
  simp [test] at * <;> grind

end Talmud.BaalbekGarlicCriteria
