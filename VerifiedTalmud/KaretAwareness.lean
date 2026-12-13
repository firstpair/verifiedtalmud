import VerifiedTalmud.Catalog

namespace Talmud.KaretAwareness
open Catalog
set_option autoImplicit false

def lapse (p : Person) (k n : Prop) := p=«rabbi-yochanan-b-napacha» ∧ k ∨ p=«rabbi-shimon-b-lakish» ∧ k ∧ n

theorem difference (k n : Prop) : (lapse «rabbi-yochanan-b-napacha» k n ∧ ¬ lapse «rabbi-shimon-b-lakish» k n) ↔ k ∧ ¬n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold lapse at *
  grind

theorem knowledge (k n b : Prop) (x : lapse «rabbi-shimon-b-lakish» k n) (h : ¬n ∨ b) : b ∧ lapse «rabbi-yochanan-b-napacha» k n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold lapse at *
  grind

end Talmud.KaretAwareness
