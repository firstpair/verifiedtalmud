import VerifiedTalmud.Catalog

namespace Talmud.InterruptedSeven
open Catalog

/- SOURCE: Niddah 33b:2–5.
MODELING: Rava tests cancelling either one or seven days. The reply limits the continuity objection to ziva. Retain his independent upper bound of one for this event. This does not settle the question. -/

def survives (p : Person) (strict ziva : Prop) (n : Nat) := p=rava ∧ (n=1 ∨ n=7) ∧ n≤1 ∧ (n=1 → ¬strict ∧ ¬ziva)

theorem noneLeft (z : Prop) (n : Nat) : ¬survives rava True z n := by
  unfold survives at *
  grind

theorem reopened (z : Prop) (n : Nat) : survives rava False z n ↔ ¬z ∧ n=1 := by
  unfold survives at *
  grind

end Talmud.InterruptedSeven
