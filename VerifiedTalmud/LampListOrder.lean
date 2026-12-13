import VerifiedTalmud.Catalog

namespace Talmud.LampListOrder
open Catalog

/- SOURCE: Yoma 15a:6–7.
MODELING: Abaye distinguishes listing lamp groups for instruction from setting their order. Compare the two-then-five listing with five-then-two performance, counting individual lamps. -/

def lampListOrder (p : Person) (first : Nat) (second : Nat) := p=abaye ∧ (first=5 ∧ second=2)

theorem criterion (first : Nat) (second : Nat) (h : lampListOrder abaye first second) : first+second=7 ∧ second+first=7 := by
  unfold lampListOrder at *
  grind

theorem consequence (first : Nat) (second : Nat) : lampListOrder abaye first second ↔ first+second=7 ∧ first=second+3 := by
  unfold lampListOrder at *
  grind

end Talmud.LampListOrder
