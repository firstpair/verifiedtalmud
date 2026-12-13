import VerifiedTalmud.Catalog

namespace Talmud.PatientSeat
open Catalog
set_option autoImplicit false

def visit (p : Person) (b c w : Prop) := p=«rav» ∧ (¬b ∧ ¬c ∧ w)

theorem seating (b c w : Prop) (x : w) : ¬visit «rav» b c w ↔ b ∨ c := by
  unfold visit at *
  grind

theorem change (b c w : Prop) (x : ¬visit «rav» b c w) (y : visit «rav» False c w) : b ∧ ¬c ∧ w := by
  unfold visit at *
  grind

end Talmud.PatientSeat
