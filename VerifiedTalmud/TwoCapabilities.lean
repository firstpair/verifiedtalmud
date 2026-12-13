import VerifiedTalmud.Catalog

namespace Talmud.TwoCapabilities
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:1:15.
MODELING: Compare the two leniencies invoked for age with tests of either capacity alone. Both capacities clear only this exemption screen. -/

def combined (walking : Prop) (rejoicing : Prop) := walking ∧ rejoicing

theorem eitherInabilitySuffices (walking : Prop) (rejoicing : Prop) : ¬combined walking rejoicing ∧ (walking ∨ rejoicing) ↔ ¬(walking ↔ rejoicing) := by
  unfold combined at *
  grind

theorem whichRestorationHelps (walking : Prop) (rejoicing : Prop) : ¬combined walking rejoicing ∧ combined True rejoicing ↔ ¬walking ∧ rejoicing := by
  unfold combined at *
  grind

end Talmud.TwoCapabilities
