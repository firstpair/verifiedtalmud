import VerifiedTalmud.Catalog

namespace Talmud.JosephDeposits
open Catalog

/- SOURCE: Sanhedrin 110a:12.
MODELING: Hama’s three deposits attributed to Joseph. Treat the recipients as disjoint and the future deposit as the unassigned remainder. No emperor identification assumed. -/

def record (p : Person) (korah : Nat) (emperor : Nat) (future : Nat) (total : Nat) := p=«joseph» ∧ total=3 ∧ korah=1 ∧ emperor=1 ∧ korah+emperor+future=total

theorem unrevealedBalance (korah : Nat) (emperor : Nat) (future : Nat) (total : Nat) : record «joseph» korah emperor future total → future=1 := by
  unfold record at *
  grind

theorem doubleShare (korah : Nat) (emperor : Nat) (future : Nat) (total : Nat) : record «joseph» korah emperor future total → korah+emperor=2*future := by
  unfold record at *
  grind

end Talmud.JosephDeposits
