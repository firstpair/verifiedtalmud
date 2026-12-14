import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 29a:11-12. Rabban Shimon ben Gamliel’s general restriction is read with a possible exception for illness.
MODEL: Model only the last suggested reconciliation. Compare its permission with the baraita’s first rule taken literally where explicit personal wording prevents delegation.
-/
namespace Talmud.DelegationOnIllness
open Catalog

def test (v : Person) (s i : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((i ↔ ¬s))

theorem criterion (s i : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» s i ∨ test «rabban-shimon-b-gamliel-(ii)» (¬s) i) ∧ ¬(test «rabban-shimon-b-gamliel-(ii)» s i ∧ test «rabban-shimon-b-gamliel-(ii)» (¬s) i) := by
  simp [test] at * <;> grind

theorem boundary (s i : Prop) (h : ¬test «rabban-shimon-b-gamliel-(ii)» s i) :
    test «rabban-shimon-b-gamliel-(ii)» (¬s) i ∧ test «rabban-shimon-b-gamliel-(ii)» s (¬i) ∧ ¬test «rabban-shimon-b-gamliel-(ii)» (¬s) (¬i) := by
  simp [test] at * <;> grind

end Talmud.DelegationOnIllness
