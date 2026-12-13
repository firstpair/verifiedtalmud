import VerifiedTalmud.Catalog

namespace Talmud.SquillMarker
open Catalog

/- SOURCE: Beitzah 25b:3.
MODELING: Rami bar Abba’s squill image using the boundary-marker gloss. One-dimensional field ending at the fixed marker, with two successive extensions beyond the edge. -/

def over (p : Person) (edge : Nat) (first : Nat) := p=«rami-b-abba» ∧ edge<first

theorem firstCrossing (edge : Nat) (first : Nat) (second : Nat) : ¬over «rami-b-abba» edge first → (over «rami-b-abba» edge (first+second) ↔ edge-first<second) := by
  unfold over at *
  grind

theorem persistentExcess (edge : Nat) (first : Nat) (second : Nat) : over «rami-b-abba» edge first → (first+second)-edge=(first-edge)+second := by
  unfold over at *
  grind

end Talmud.SquillMarker
