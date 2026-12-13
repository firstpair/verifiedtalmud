import VerifiedTalmud.Catalog

namespace Talmud.NarrowMouth
open Catalog

/- SOURCE: Chagigah 21b:4.
MODELING: Rava’s objection concerns an opening smaller than the connecting tube. Compare diameters only in equal units, with other conditions fixed. -/

def narrow (p : Person) (mouth : Nat) (tube : Nat) := p=rava ∧ (mouth<tube)

theorem criterion (mouth : Nat) (tube : Nat) : narrow rava mouth tube ∧ ¬narrow rava (mouth+1) tube ↔ mouth+1=tube := by
  unfold narrow at *
  grind

theorem consequence (mouth : Nat) (tube : Nat) (k : Nat) : narrow rava (mouth+k) tube ↔ k<tube-mouth := by
  unfold narrow at *
  grind

end Talmud.NarrowMouth
