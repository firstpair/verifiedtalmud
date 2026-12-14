import VerifiedTalmud.Catalog

namespace Talmud.GavlaSilence
open Catalog
set_option autoImplicit false

def instruction (p : Person) (s a c l w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∧ c ∧ l ∧ w ∧ (a → ¬c ∨ ¬l ∨ ¬w))

theorem inference (s a c l w : Prop) (x : instruction «rabbi-yochanan-b-napacha» s a c l w) : s ∧ ¬a ∧ ¬(s → a) := by
  unfold instruction at *
  grind

theorem limited (s a c l w : Prop) (x : instruction «rabbi-yochanan-b-napacha» s a c l w) (i : Prop) (h : s ∧ i → a) : ¬i ∧ (s ∧ ¬a) := by
  unfold instruction at *
  grind

end Talmud.GavlaSilence
