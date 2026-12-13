import VerifiedTalmud.Catalog

namespace Talmud.ChildCondition
open Catalog
set_option autoImplicit false

def trigger (s c u : Prop) := c ∧ (¬s ∨ u)

theorem difference (c u : Prop) : trigger False c u ∧ ¬trigger True c u ↔ c ∧ ¬u := by
  unfold trigger at *
  grind

theorem uncertain (s c : Prop) : trigger s c True ∧ ¬trigger s c False ↔ s ∧ c := by
  unfold trigger at *
  grind

end Talmud.ChildCondition
