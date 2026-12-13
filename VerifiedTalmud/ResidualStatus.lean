import VerifiedTalmud.Catalog

namespace Talmud.ResidualStatus
open Catalog
set_option autoImplicit false

def residue (p : Person) (late distant communal : Prop) :=
  p = «rabbi-yochanan-b-napacha» ∧ (late ∨ distant ∨ communal)

theorem qualification (l d c : Prop) : (residue «rabbi-yochanan-b-napacha» l d c ∧ ¬residue «rabbi-yochanan-b-napacha» l d False) ↔ c ∧ ¬l ∧ ¬d := by
  unfold residue at *
  grind

theorem diagnose (l d c : Prop) (h : residue «rabbi-yochanan-b-napacha» l d c) (n : ¬c) (x : ¬(l ∧ d)) : (l ↔ ¬d) ∧ (d ↔ ¬l) := by
  unfold residue at *
  grind

end Talmud.ResidualStatus
