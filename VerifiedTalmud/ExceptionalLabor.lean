import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalLabor
open Catalog
set_option autoImplicit false

def cases (p : Person) (u d l : Prop) := p=«rav-yosef-b-chiyya» ∧ (u ∧ (d ∨ l))

theorem common (u d l : Prop) (x : cases «rav-yosef-b-chiyya» u d l) : cases «rav-yosef-b-chiyya» u l d ∧ ¬ cases «rav-yosef-b-chiyya» False d l := by
  unfold cases at *
  grind

theorem distinct (u d l : Prop) : (cases «rav-yosef-b-chiyya» u d l ∧ ¬ cases «rav-yosef-b-chiyya» u d False) ↔ u ∧ ¬d ∧ l := by
  unfold cases at *
  grind

end Talmud.ExceptionalLabor
