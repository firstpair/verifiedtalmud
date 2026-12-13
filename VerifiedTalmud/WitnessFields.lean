import VerifiedTalmud.Catalog

namespace Talmud.WitnessFields
open Catalog
set_option autoImplicit false

/- Use only calendar and place questions. Exclude the separate
   questions of identification and warning. -/
def agrees (p : Person) (core calendar jubilee : Prop) :=
  core ∧ (p ≠ «rabbi-yose-b-chalafta» → calendar) ∧ (p = «shimon-bar-yochai» → jubilee)

theorem divergence (c k j : Prop) :
    agrees «rabbi-yose-b-chalafta» c k j ∧ ¬agrees «shimon-bar-yochai» c k j ↔
      c ∧ (¬k ∨ ¬j) := by
  simp [agrees,show «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» by decide,
    show «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» by decide]
  grind

theorem extra (c k j : Prop) :
    c ∧ k ∧ ¬agrees «shimon-bar-yochai» c k j ↔ c ∧ k ∧ ¬j := by
  simp [agrees,show «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» by decide]
  grind

end Talmud.WitnessFields
