import VerifiedTalmud.Catalog

namespace Talmud.CourtAndAgent
open Catalog

/- SOURCE: Eruvin 32a:3–6.
MODELING: Use Sheshet's proposed two deadlines for presumptions, not actual completion times. The full day consists of two equal intervals. -/

def court (halfDay : Nat) (elapsed : Nat) := halfDay≤elapsed

def ordinary (p : Person) (halfDay : Nat) (elapsed : Nat) := p=«rav-sheshet» ∧ 2*halfDay≤elapsed

theorem oneDirection (halfDay : Nat) (elapsed : Nat) : ordinary «rav-sheshet» halfDay elapsed → court halfDay elapsed := by
  unfold court ordinary at *
  grind

theorem misleadingComparison (halfDay : Nat) : 0<halfDay → court halfDay halfDay ∧ ¬ordinary «rav-sheshet» halfDay halfDay := by
  unfold court ordinary at *
  grind

end Talmud.CourtAndAgent
