import VerifiedTalmud.Catalog

namespace Talmud.LivingFleshAssignment
open Catalog
set_option autoImplicit false

def source (p : Person) (l f : Prop) := (p=«rabbi-yochanan-b-napacha» ∧ l ∧ ¬f) ∨ (p=«rabbi-shimon-b-lakish» ∧ l ∧ f)

theorem common (l f : Prop) : (source «rabbi-yochanan-b-napacha» l f ∨ source «rabbi-shimon-b-lakish» l f) ↔ l := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold source at *
  grind

theorem switch (l f : Prop) (h : source «rabbi-yochanan-b-napacha» l f) : source «rabbi-shimon-b-lakish» l (¬f) ∧ ¬source «rabbi-shimon-b-lakish» (¬l) f := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold source at *
  grind

end Talmud.LivingFleshAssignment
