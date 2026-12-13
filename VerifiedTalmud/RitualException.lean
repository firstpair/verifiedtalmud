import VerifiedTalmud.Catalog

namespace Talmud.RitualException
open Catalog
set_option autoImplicit false

def exception (p : Person) (c u : Prop) := p=«shimon-bar-yochai» ∧ (¬c ∧ u)

theorem transfer (c u : Prop) (x : exception «shimon-bar-yochai» c u) : ¬(¬c → ¬u) ∧ ¬(u → c) := by
  unfold exception at *
  grind

theorem singleTest (c u t : Prop) (x : exception «shimon-bar-yochai» c u) : ¬((c ↔ t) ∧ (u ↔ t)) := by
  unfold exception at *
  grind

end Talmud.RitualException
