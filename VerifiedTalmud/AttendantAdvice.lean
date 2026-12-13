import VerifiedTalmud.Catalog

namespace Talmud.AttendantAdvice
open Catalog
set_option autoImplicit false

def advice (p : Person) (l i : Prop) := p=«rav» ∧ l ∧ ¬i ∨ p=«rav-yirmeyah-b-abba» ∧ l ∧ i

theorem common (l i : Prop) (x : advice «rav» l i ∨ advice «rav-yirmeyah-b-abba» l i) : l ∧ (i ↔ advice «rav-yirmeyah-b-abba» l i) := by
  have distinct : «rav» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold advice at *
  grind

theorem contrast (l i : Prop) (h : advice «rav» l i) : advice «rav-yirmeyah-b-abba» l (¬i) ∧ ¬(l → i) := by
  have distinct : «rav» ≠ «rav-yirmeyah-b-abba» := by decide
  unfold advice at *
  grind

end Talmud.AttendantAdvice
