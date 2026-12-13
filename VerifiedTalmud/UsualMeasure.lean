import VerifiedTalmud.Catalog

namespace Talmud.UsualMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 4:3:6.
MODELING: Yohanan’s gloss as a lower bound rather than exact equality. Work in common units, ignoring independent ceilings. -/

def minimum (p : Person) (usual : Nat) (actual : Nat) := p=«rabbi-yochanan-b-napacha» ∧ usual≤actual

theorem excessCases (usual : Nat) (actual : Nat) : minimum «rabbi-yochanan-b-napacha» usual actual ∧ usual≠actual ↔ usual<actual := by
  unfold minimum at *
  grind

theorem correctionAmount (usual : Nat) (actual : Nat) (extra : Nat) : ¬minimum «rabbi-yochanan-b-napacha» usual actual → (minimum «rabbi-yochanan-b-napacha» usual (actual+extra) ↔ usual-actual≤extra) := by
  unfold minimum at *
  grind

end Talmud.UsualMeasure
