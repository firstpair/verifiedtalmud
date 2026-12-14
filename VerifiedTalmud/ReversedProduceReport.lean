import VerifiedTalmud.Catalog

namespace Talmud.ReversedProduceReport
open Catalog
set_option autoImplicit false

def recover (p : Person) (w d t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ d≤t ∨ p=«rabbi-shimon-b-lakish» ∧ w≤t

theorem interval (w d t : Nat) : (recover «rabbi-shimon-b-lakish» w d t ∧ ¬recover «rabbi-yochanan-b-napacha» w d t) ↔ w≤t ∧ t<d := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold recover at *
  grind

theorem collapse (w d : Nat) (x : w≤d) : (recover «rabbi-yochanan-b-napacha» w d w ↔ recover «rabbi-shimon-b-lakish» w d w) ↔ d=w := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold recover at *
  grind

end Talmud.ReversedProduceReport
