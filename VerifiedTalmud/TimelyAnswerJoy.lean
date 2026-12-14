import VerifiedTalmud.Catalog

namespace Talmud.TimelyAnswerJoy
open Catalog
set_option autoImplicit false

def interpret (p : Person) (a t x y : Prop) := p=«rav-zera» ∧ ((x ↔ a) ∧ (y ↔ a ∧ t))

theorem division (a t x y : Prop) (h : interpret «rav-zera» a t x y) : (y → x) ∧ (x≠y ↔ a ∧ ¬t) := by
  unfold interpret at *
  grind

theorem variation (a x y t z : Prop) (h : interpret «rav-zera» a False x y) (k : interpret «rav-zera» a True t z) : (x ↔ t) ∧ (y≠z ↔ a) := by
  unfold interpret at *
  grind

end Talmud.TimelyAnswerJoy
