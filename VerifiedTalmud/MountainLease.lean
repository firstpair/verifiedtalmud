import VerifiedTalmud.Catalog

namespace Talmud.MountainLease
open Catalog
set_option autoImplicit false

def lease (p : Person) (l f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬l ∧ f ∨ p=«rabbi-yehoshua-b-levi» ∧ (l ∨ f)

theorem options (l f : Prop) (h : lease «rabbi-yochanan-b-napacha» l f ∨ lease «rabbi-yehoshua-b-levi» l f) (x : ¬f) : (lease «rabbi-yochanan-b-napacha» l f ↔ ¬l) ∧ (lease «rabbi-yehoshua-b-levi» l f ↔ l) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold lease at *
  grind

theorem common (l f : Prop) : (lease «rabbi-yochanan-b-napacha» l f ∧ lease «rabbi-yehoshua-b-levi» l f) ↔ ¬l ∧ f := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold lease at *
  grind

end Talmud.MountainLease
