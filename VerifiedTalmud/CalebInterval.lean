import VerifiedTalmud.Catalog

namespace Talmud.CalebInterval
open Catalog

/- SOURCE: Zevachim 118b:16–17.
MODELING: Caleb’s ages and the optional parity argument for the allotment period. -/

def record (p : Person) (crossing : Nat) (division : Nat) (first : Nat) := p=«caleb» ∧ crossing=78 ∧ division=85 ∧ crossing+first=division

theorem derivedInterval (crossing : Nat) (division : Nat) (first : Nat) : record «caleb» crossing division first → first=7 := by
  unfold record at *
  grind

theorem parityTest (crossing : Nat) (division : Nat) (first : Nat) (second : Nat) : record «caleb» crossing division first → (first+second=14 ↔ first=second) := by
  unfold record at *
  grind

end Talmud.CalebInterval
