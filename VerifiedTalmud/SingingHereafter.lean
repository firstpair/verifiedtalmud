import VerifiedTalmud.Catalog

namespace Talmud.SingingHereafter
open Catalog
set_option autoImplicit false

def promise (p : Person) (c r f : Prop) := (p=«rabbi-yehoshua-b-levi» ∧ (c → f)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (r → f))

theorem shared (c r f : Prop) (x : promise «rabbi-yehoshua-b-levi» c r f) (y : promise «rabbi-yochanan-b-napacha» c r f) (h : ¬f) : ¬c ∧ ¬r := by
  have distinct : «rabbi-yehoshua-b-levi» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold promise at *
  grind

theorem different (c r : Prop) : (promise «rabbi-yehoshua-b-levi» c r False ∧ ¬promise «rabbi-yochanan-b-napacha» c r False) ↔ ¬c ∧ r := by
  have distinct : «rabbi-yehoshua-b-levi» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold promise at *
  grind

end Talmud.SingingHereafter
