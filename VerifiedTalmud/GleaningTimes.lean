import VerifiedTalmud.Catalog

namespace Talmud.GleaningTimes
open Catalog
set_option autoImplicit false

def release (p : Person) (e v t : Nat) := (p=«rabbi-yochanan-b-napacha» ∧ e≤t) ∨ (p=«rabbi-shimon-b-lakish» ∧ v≤t)

theorem interval (e v t : Nat) : (release «rabbi-yochanan-b-napacha» e v t ∧ ¬release «rabbi-shimon-b-lakish» e v t) ↔ e≤t ∧ t<v := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold release at *
  grind

theorem joint (e v t : Nat) : (release «rabbi-yochanan-b-napacha» e v t ∧ release «rabbi-shimon-b-lakish» e v t) ↔ max e v≤t := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold release at *
  grind

end Talmud.GleaningTimes
