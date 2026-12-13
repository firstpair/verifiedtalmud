import VerifiedTalmud.Catalog

namespace Talmud.BeitarInstruction
open Catalog

/- SOURCE: Gittin 58a:7.
MODELING: Shmuel transmits nested counts of four hundred. Count pupil places rather than unique inhabitants. -/

def inventory (p : Person) (buildings : Nat) (teachers : Nat) (pupils : Nat) := p=«shmuel-(amora)» ∧ buildings=400 ∧ teachers=400*buildings ∧ pupils=400*teachers

theorem nestedTotal (buildings : Nat) (teachers : Nat) (pupils : Nat) : inventory «shmuel-(amora)» buildings teachers pupils → teachers=160000 ∧ pupils=64000000 := by
  unfold inventory at *
  grind

theorem perBuilding (buildings : Nat) (teachers : Nat) (pupils : Nat) : inventory «shmuel-(amora)» buildings teachers pupils → pupils-160000=160000*(buildings-1) := by
  unfold inventory at *
  grind

end Talmud.BeitarInstruction
