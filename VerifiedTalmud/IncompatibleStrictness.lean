import VerifiedTalmud.Catalog

namespace Talmud.IncompatibleStrictness
open Catalog

/- SOURCE: Eruvin 7a:6–8.
MODELING: For the one- versus two-vertebra deficiency thresholds compare when the same count would have to be treated as both sufficient and insufficient under opposite applications of strictness. -/

def shammai (missing : Nat) := 2≤missing

def hillel (missing : Nat) := 1≤missing

theorem uniqueConflict (missing : Nat) : ¬(shammai missing ↔ hillel missing) ↔ missing=1 := by
  unfold shammai hillel at *
  grind

theorem directionOfConflict (missing : Nat) : (hillel missing ∧ ¬shammai missing ↔ missing=1) ∧ ¬(shammai missing ∧ ¬hillel missing) := by
  unfold shammai hillel at *
  grind

end Talmud.IncompatibleStrictness
