import VerifiedTalmud.Catalog

namespace Talmud.OppositeIntercalation
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 8:6:3.
MODELING: Ila’s two qualifications run in opposite chronological directions for vow and rental. Test whether both chronological conditions apply, assuming distinct times. -/

def oppositeIntercalation (p : Person) (vow : Nat) (leap : Nat) (lease : Nat) := p=«rabbi-ila-jerusalem» ∧ (vow<leap ∧ leap<lease)

theorem criterion (vow : Nat) (leap : Nat) (lease : Nat) (h : oppositeIntercalation «rabbi-ila-jerusalem» vow leap lease) : vow+2≤lease := by
  unfold oppositeIntercalation at *
  grind

theorem consequence (vow : Nat) (leap : Nat) (lease : Nat) (h : lease=vow+2) : oppositeIntercalation «rabbi-ila-jerusalem» vow leap lease ↔ leap=vow+1 := by
  unfold oppositeIntercalation at *
  grind

end Talmud.OppositeIntercalation
