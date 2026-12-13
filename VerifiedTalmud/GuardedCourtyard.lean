import VerifiedTalmud.Catalog

namespace Talmud.GuardedCourtyard
open Catalog
set_option autoImplicit false

def gate (p : Person) (h s : Prop) := (p=«rabbi-yannai» ∧ h) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (h ∨ s))

theorem distinguish (h s : Prop) : gate «rabbi-yochanan-b-napacha» h s ∧ ¬gate «rabbi-yannai» h s ↔ ¬h ∧ s := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold gate at *
  grind

theorem openAccess (h s : Prop) (x : ¬s) : (gate «rabbi-yochanan-b-napacha» h s ↔ gate «rabbi-yannai» h s) ∧ (gate «rabbi-yochanan-b-napacha» h s ↔ h) := by
  have distinct : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold gate at *
  grind

end Talmud.GuardedCourtyard
