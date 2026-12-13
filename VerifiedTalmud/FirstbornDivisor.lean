import VerifiedTalmud.Catalog

namespace Talmud.FirstbornDivisor
open Catalog

/- SOURCE: Niddah 44b:3.
MODELING: Count one extra share unit for primogeniture. Earlier includes the firstborn. Following Rava, later births do not increase the divisor for the extra portion. No formula for distributing the ordinary residue is asserted. -/

def rule (p : Person) (earlier : Nat) (denominator : Nat) := p=rava ∧ 0<earlier ∧ denominator=earlier+1

def unfiltered (earlier : Nat) (later : Nat) (denominator : Nat) := denominator=earlier+later+1

theorem whenTheCountsCoincide (earlier : Nat) (later : Nat) (denominator : Nat) : rule rava earlier denominator → (unfiltered earlier later denominator ↔ later=0) := by
  unfold rule unfiltered at *
  grind

theorem movingOneBirth (earlier : Nat) (later : Nat) (denominator : Nat) : rule rava earlier denominator → 0<later → rule rava (earlier+1) (denominator+1) ∧ earlier+1+(later-1)+1=earlier+later+1 := by
  unfold rule at *
  grind

end Talmud.FirstbornDivisor
