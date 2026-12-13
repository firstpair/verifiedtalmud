import VerifiedTalmud.Catalog

namespace Talmud.IraTeaching
open Catalog

/- SOURCE: Eruvin 63a:22.
MODELING: Hamnuna’s reconciliation places concealment during Ira’s life and public teaching afterward. Use the first later tick as the boundary. -/

def timeline (p : Person) (hidden : Nat) (publicTime : Nat) (boundary : Nat) := p=«ira-the-jairite» ∧ hidden<boundary ∧ boundary≤publicTime

theorem temporalSeparation (hidden : Nat) (publicTime : Nat) (boundary : Nat) : timeline «ira-the-jairite» hidden publicTime boundary → hidden<publicTime := by
  unfold timeline at *
  grind

theorem tightChronology (hidden : Nat) (boundary : Nat) : timeline «ira-the-jairite» hidden (hidden+1) boundary ↔ boundary=hidden+1 := by
  unfold timeline at *
  grind

end Talmud.IraTeaching
