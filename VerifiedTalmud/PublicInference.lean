import VerifiedTalmud.Catalog

namespace Talmud.PublicInference
open Catalog
set_option autoImplicit false

def precedent (p : Person) (e m : Prop) := p=«rabbi-zechariah-b-avkolas» ∧ (¬(e ∧ m))

theorem objection (e m : Prop) (x : precedent «rabbi-zechariah-b-avkolas» e m) (h : m) : ¬e ∧ precedent «rabbi-zechariah-b-avkolas» e False := by
  unfold precedent at *
  grind

theorem limit (m : Prop) : (precedent «rabbi-zechariah-b-avkolas» True m ∧ precedent «rabbi-zechariah-b-avkolas» False m) ↔ ¬m := by
  unfold precedent at *
  grind

end Talmud.PublicInference
