import VerifiedTalmud.Catalog

namespace Talmud.AlternatingBoards
open Catalog

/- SOURCE: Sukkah 37a:3.
MODELING: Meir’s concession for narrow boards under an alternating layout with full-width gaps filled with fit roofing. Use common units and a fixed four-handbreadth threshold. -/

def concession (p : Person) (width : Nat) (gap : Nat) (four : Nat) (filled : Prop) := p=«rabbi-meir» ∧ (width<four ∧ width=gap ∧ filled)

theorem criterion (width : Nat) (gap : Nat) (four : Nat) (filled : Prop) : concession «rabbi-meir» width gap four filled ↔ width<four ∧ width+gap=2*width ∧ filled := by
  unfold concession at *
  grind

theorem consequence (width : Nat) (gap : Nat) (four : Nat) (filled : Prop) (h : concession «rabbi-meir» width gap four filled) : ¬concession «rabbi-meir» (width+1) (gap+1) four filled ↔ width+1=four := by
  unfold concession at *
  grind

end Talmud.AlternatingBoards
