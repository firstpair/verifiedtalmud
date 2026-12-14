import VerifiedTalmud.Catalog

namespace Talmud.StringencyDirection
open Catalog

/- SOURCE: Niddah 33a:14–15.
MODELING: Use true for the stricter transmission result. Rava reads the word “upon” as requiring strict contact. Same represents a proposal to identify the two modes. -/

def ruling (p : Person) (contact : Prop) := p=rava ∧ contact

def parity (same : Prop) (contact : Prop) (bedding : Prop) := same ↔ (contact ↔ bedding)

theorem remainingParity (same : Prop) (contact : Prop) (bedding : Prop) : ruling rava contact → parity same contact bedding → (same ↔ bedding) := by
  unfold ruling parity at *
  grind

theorem exclusion (same : Prop) (contact : Prop) (bedding : Prop) : parity same contact bedding → ¬bedding → same → ¬ruling rava contact := by
  unfold ruling parity at *
  grind

end Talmud.StringencyDirection
