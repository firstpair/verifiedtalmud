import VerifiedTalmud.Catalog

namespace Talmud.PoorBed
open Catalog

/- SOURCE: Bava Kamma 6b:16.
MODELING: Rava invokes the burden of proof against recovering a better bed’s value on uncertainty. Assume the lower amount undisputed. -/

def poorBed (p : Person) (low : Nat) (high : Nat) (proof : Prop) := p=rava ∧ (low<high ∧ ¬proof)

theorem criterion (low : Nat) (high : Nat) (proof : Prop) : poorBed rava low high proof ↔ 0<high-low ∧ ¬proof := by
  unfold poorBed at *
  grind

theorem consequence (low : Nat) (high : Nat) (proof : Prop) (k : Nat) : poorBed rava (low+k) (high+k) proof ↔ poorBed rava low high proof := by
  unfold poorBed at *
  grind

end Talmud.PoorBed
