import VerifiedTalmud.Catalog

namespace Talmud.CaravanDivision
open Catalog

/- SOURCE: Bava Kamma 116b:10–12.
MODELING: Use Rami bar Hama's partner case, restricting the recovered amount to at most one share. Individual means the amount set apart for the rescuer alone rather than an ultimate allocation from the common pool. No consent is an additional premise. -/

def allocation (p : Person) (rescued : Nat) (share : Nat) (individual : Nat) (declared : Prop) := p=«rami-b-hama» ∧ rescued≤share ∧ ((declared ∧ individual=rescued) ∨ (¬declared ∧ individual=0))

theorem evidenceOfDivision (rescued : Nat) (share : Nat) (individual : Nat) (declared : Prop) : allocation «rami-b-hama» rescued share individual declared → 0<rescued → (0<individual ↔ declared) := by
  unfold allocation at *
  grind

theorem ambiguousOutcome (rescued : Nat) (share : Nat) (individual : Nat) : allocation «rami-b-hama» rescued share individual True ∧ allocation «rami-b-hama» rescued share individual False ↔ rescued=0 ∧ individual=0 := by
  unfold allocation at *
  grind

end Talmud.CaravanDivision
