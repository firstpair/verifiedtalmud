import VerifiedTalmud.Catalog

namespace Talmud.MidianDeparture
open Catalog
set_option autoImplicit false

def delay (p : Person) (j a f : Prop) := p=«balaam» ∧ ((j → a) ∧ (a → f))

theorem inference (j a f : Prop) (x : delay «balaam» j a f) (h : ¬f) : ¬j ∧ ¬a := by
  unfold delay at *
  grind

theorem indirect (j f : Prop) : (delay «balaam» j True f ∨ delay «balaam» j False f) ↔ (j → f) := by
  unfold delay at *
  grind

end Talmud.MidianDeparture
