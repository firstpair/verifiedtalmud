import VerifiedTalmud.Catalog

namespace Talmud.RescueReason
open Catalog
set_option autoImplicit false

def response (p : Person) (f a : Prop) := p=«rav-yosef-b-chiyya» ∧ (f ∨ a)

theorem either (f a : Prop) : ¬response «rav-yosef-b-chiyya» f a ↔ ¬f ∧ ¬a := by
  unfold response at *
  grind

theorem isolate (f a : Prop) (h : response «rav-yosef-b-chiyya» f a) : ¬(f ∧ a) ↔ ¬(f ↔ a) := by
  unfold response at *
  grind

end Talmud.RescueReason
