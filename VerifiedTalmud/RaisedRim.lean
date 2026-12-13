import VerifiedTalmud.Catalog

namespace Talmud.RaisedRim
open Catalog

/- SOURCE: Bava Kamma 51b:5–6.
MODELING: Rava extends the dispute over responsibility to the stone at the rim. Track only completion to exactly ten handbreadths from below, without settling allocation. -/

def completion (p : Person) (depth : Nat) (rise : Nat) := p=rava ∧ depth<10 ∧ depth+rise=10

theorem positiveIncrement (depth : Nat) (rise : Nat) : completion rava depth rise → 0<rise ∧ rise=10-depth := by
  unfold completion at *
  grind

theorem reallocatingOneUnit (depth : Nat) (rise : Nat) : completion rava depth rise → (completion rava (depth+1) (rise-1) ↔ 1<rise) := by
  unfold completion at *
  grind

end Talmud.RaisedRim
