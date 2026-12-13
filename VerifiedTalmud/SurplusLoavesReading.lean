import VerifiedTalmud.Catalog

namespace Talmud.SurplusLoavesReading
open Catalog

/- SOURCE: Menachot 98a:15–19.
MODELING: Use two stacks and Rabbi's stated exceptional treatment of two sevens. Ignored means disregarding one top loaf in each, allowed here only for sevens. Adjacency records the explanation of the incense requirement. The report direction between Rav Hisda and Rav Hamnuna is uncertain. -/

def fits (p : Person) (leftCount : Nat) (rightCount : Nat) (ignored : Prop) (adjacent : Prop) := p=rabi ∧ adjacent ∧ ((¬ignored ∧ leftCount=6 ∧ rightCount=6) ∨ (ignored ∧ leftCount=7 ∧ rightCount=7))

def totalTest (leftCount : Nat) (rightCount : Nat) := leftCount+rightCount=12

theorem unevenArrangement (leftCount : Nat) (rightCount : Nat) (ignored : Prop) (adjacent : Prop) : totalTest leftCount rightCount → adjacent → (fits rabi leftCount rightCount ignored adjacent ↔ leftCount=rightCount ∧ ¬ignored) := by
  unfold fits totalTest at *
  grind

theorem uniqueSurplus (leftCount : Nat) (rightCount : Nat) (ignored : Prop) (adjacent : Prop) : fits rabi leftCount rightCount ignored adjacent → (12<leftCount+rightCount ↔ ignored ∧ leftCount+rightCount=14 ∧ leftCount=rightCount) := by
  unfold fits at *
  grind

end Talmud.SurplusLoavesReading
