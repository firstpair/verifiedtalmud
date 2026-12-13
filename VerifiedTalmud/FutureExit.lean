import VerifiedTalmud.Catalog

namespace Talmud.FutureExit
open Catalog
set_option autoImplicit false

def fit (p : Person) (f n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ f ∨ p=«rabbi-shimon-b-lakish» ∧ n

theorem premature (f n : Prop) : fit «rabbi-yochanan-b-napacha» f n ∧ ¬fit «rabbi-shimon-b-lakish» f n ↔ f ∧ ¬n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold fit at *
  grind

theorem portions (f n : Prop) (x : n → f) (h : ¬fit «rabbi-yochanan-b-napacha» f n) : ¬fit «rabbi-shimon-b-lakish» f n ∧ ¬n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold fit at *
  grind

end Talmud.FutureExit
