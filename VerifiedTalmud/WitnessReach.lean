import VerifiedTalmud.Catalog

namespace Talmud.WitnessReach
open Catalog
set_option autoImplicit false

def scope (p : Person) (c d x : Prop) := p=«rabbi-meir» ∧ x ∨ p=«rabbi-yose-b-chalafta» ∧ (x ↔ c ∨ d)

theorem exception (c d : Prop) : (scope «rabbi-meir» c d True ∧ scope «rabbi-yose-b-chalafta» c d False) ↔ ¬c ∧ ¬d := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold scope at *
  grind

theorem permanent (c x : Prop) : (scope «rabbi-yose-b-chalafta» c True x ∧ scope «rabbi-yose-b-chalafta» c False x) ↔ c ∧ x := by
  have distinct : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold scope at *
  grind

end Talmud.WitnessReach
