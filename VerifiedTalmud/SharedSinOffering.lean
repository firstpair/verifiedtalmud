import VerifiedTalmud.Catalog
/-! 23a:2. DISPUTE Two people eat one piece each, only one piece being forbidden. Distinguish a shared sin offering from separate provisional guilt offerings. -/
namespace Talmud.SharedSinOffering
open Catalog

inductive Plan where | twoProvisional | oneShared | other deriving DecidableEq
def compatible (p : Person) (x : Plan) :=
  (p = «rabbi-akiva» ∧ x = .twoProvisional) ∨ (p = «shimon-bar-yochai» ∧ x = .oneShared) ∨
  (p = «rabbi-yose-b-chalafta» ∧ x ≠ .oneShared)

theorem objection (x : Plan) (h : compatible «shimon-bar-yochai» x) :
    ¬compatible «rabbi-yose-b-chalafta» x ∧ ¬compatible «rabbi-akiva» x := by
  simp [compatible,show «shimon-bar-yochai» ≠ «rabbi-akiva» by decide,show «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» by decide] at h
  simp [h,compatible,show «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» by decide,show «rabbi-akiva» ≠ «shimon-bar-yochai» by decide]

theorem limited : compatible «rabbi-yose-b-chalafta» .twoProvisional ∧ compatible «rabbi-yose-b-chalafta» .other ∧
    ¬compatible «rabbi-akiva» .other := by simp [compatible,show «rabbi-akiva» ≠ «rabbi-yose-b-chalafta» by decide]

end Talmud.SharedSinOffering
