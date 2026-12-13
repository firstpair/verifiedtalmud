import VerifiedTalmud.Catalog

namespace Talmud.IndefiniteHeapSelection
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:3:8.
MODELING: For each of the two separate designation examples represent assignment by zero or one. One of two measures is selected in the first, one of two heaps is repaired in the second. No claim about knowledge of which. -/

def selection (seahA : Nat) (seahB : Nat) (heapA : Nat) (heapB : Nat) := seahA+seahB=1 ∧ heapA+heapB=1

theorem exclusionWithoutIdentification (seahA : Nat) (seahB : Nat) (heapA : Nat) (heapB : Nat) : selection seahA seahB heapA heapB → (seahA=0 ↔ seahB=1) ∧ (heapB=0 ↔ heapA=1) := by
  unfold selection at *
  grind

theorem independentAmbiguity (seahA : Nat) (seahB : Nat) (heapA : Nat) (heapB : Nat) : selection seahA seahB heapA heapB → selection seahB seahA heapA heapB ∧ selection seahA seahB heapB heapA ∧ seahA≠seahB ∧ heapA≠heapB := by
  unfold selection at *
  grind

end Talmud.IndefiniteHeapSelection
