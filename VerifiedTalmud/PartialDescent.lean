import VerifiedTalmud.Catalog

namespace Talmud.PartialDescent
open Catalog

/- SOURCE: Yevamot 69a:15–18.
MODELING: Ulla contrasts Yose’s partial and Simeon ben Gamliel’s universal descendant condition. Count hypothetical classified branches, excluding vacuous universal satisfaction. -/

def partialDescent (p : Person) (excluded : Nat) (included : Nat) :=
 (p=«rabbi-yose-b-chalafta» ∧ (0<excluded)) ∨ (p=«rabban-shimon-b-gamliel-(ii)» ∧ (0<excluded ∧ included=0))

theorem contrast (excluded : Nat) (included : Nat) : partialDescent «rabbi-yose-b-chalafta» excluded included ∧ ¬partialDescent «rabban-shimon-b-gamliel-(ii)» excluded included ↔ 0<excluded ∧ 0<included := by
  have ne : «rabbi-yose-b-chalafta» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold partialDescent; grind

theorem intersection (excluded : Nat) (included : Nat) : (partialDescent «rabbi-yose-b-chalafta» excluded included ↔ partialDescent «rabban-shimon-b-gamliel-(ii)» excluded included) ↔ excluded=0 ∨ included=0 := by
  have ne : «rabbi-yose-b-chalafta» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  unfold partialDescent; grind

end Talmud.PartialDescent
