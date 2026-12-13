import VerifiedTalmud.Catalog

namespace Talmud.PublicAppointment
open Catalog
set_option autoImplicit false

def eligible (p : Person) (m c : Prop) := p=«rav-yosef-b-chiyya» ∧ (m ∨ ¬c)

theorem qualification (c : Prop) : (eligible «rav-yosef-b-chiyya» True c ∧ ¬ eligible «rav-yosef-b-chiyya» False c) ↔ c := by
  unfold eligible at *
  grind

theorem inference (m c : Prop) (h : eligible «rav-yosef-b-chiyya» m c) (x : c) : m ∧ ¬ eligible «rav-yosef-b-chiyya» (¬m) c := by
  unfold eligible at *
  grind

end Talmud.PublicAppointment
