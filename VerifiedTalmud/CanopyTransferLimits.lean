import VerifiedTalmud.Catalog

namespace Talmud.CanopyTransferLimits
open Catalog
set_option autoImplicit false

def disqualifies (p : Person) (a q : Prop) := (p=«rabbi-meir» ∧ ¬a) ∨ (p=«shimon-bar-yochai» ∧ q)

theorem reverse (a q : Prop) : (¬disqualifies «rabbi-meir» a q ∧ disqualifies «shimon-bar-yochai» a q ↔ a ∧ q) := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold disqualifies at *
  grind

theorem coincide (a q : Prop) : (disqualifies «rabbi-meir» a q ↔ disqualifies «shimon-bar-yochai» a q) ↔ a≠q := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold disqualifies at *
  grind

end Talmud.CanopyTransferLimits
