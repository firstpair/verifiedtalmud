import VerifiedTalmud.Catalog

namespace Talmud.SharedPeruta
open Catalog

/- SOURCE: Ketubot 46a:14.
MODELING: Jeremiah’s unresolved shared payment. Compare one peruta in total against a per-witness test in fine units. -/

def joint (p : Person) (first : Nat) (second : Nat) (unit : Nat) := p=«rabbi-yirmeyah» ∧ first+second≥unit

def each (first : Nat) (second : Nat) (unit : Nat) := first≥unit ∧ second≥unit

theorem splitPayment (first : Nat) (second : Nat) (unit : Nat) : first+second=unit → 0<unit → joint «rabbi-yirmeyah» first second unit ∧ ¬each first second unit := by
  unfold joint each at *
  grind

theorem doubleBoundary (first : Nat) (second : Nat) (unit : Nat) : first+second=2*unit → (each first second unit ↔ first=second) := by
  unfold each at *
  grind

end Talmud.SharedPeruta
