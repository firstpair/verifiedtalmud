import VerifiedTalmud.Catalog

namespace Talmud.IntermediateCount
open Catalog

/- SOURCE: Chullin 27b:7.
MODELING: Bar Kappara brackets the possible count between fish and livestock, excluding both endpoints. Generalize to any gap of two. -/

def intermediateCount (p : Person) (lo : Nat) (middle : Nat) (hi : Nat) := p=«bar-kappara» ∧ (lo<middle ∧ middle<hi)

theorem criterion (lo : Nat) (middle : Nat) : intermediateCount «bar-kappara» lo middle (lo+2) ↔ middle=lo+1 := by
  unfold intermediateCount at *
  grind

theorem consequence (middle : Nat) : intermediateCount «bar-kappara» 0 middle 2 ↔ middle=1 := by
  unfold intermediateCount at *
  grind

end Talmud.IntermediateCount
