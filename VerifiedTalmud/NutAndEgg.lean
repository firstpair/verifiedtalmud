import VerifiedTalmud.Catalog

namespace Talmud.NutAndEgg
open Catalog
set_option autoImplicit false

def minimum (p : Person) (w e x : Nat) := p=«rabbi-meir» ∧ w≤x ∨ p=«rabbi-yehudah-b-ilai» ∧ e≤x

theorem interval (w e x : Nat) : (minimum «rabbi-meir» w e x ∧ ¬ minimum «rabbi-yehudah-b-ilai» w e x) ↔ w≤x ∧ x<e := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold minimum at *
  grind

theorem containment (w e x : Nat) (h : w<e) (xj : minimum «rabbi-yehudah-b-ilai» w e x) : minimum «rabbi-meir» w e x ∧ ¬ minimum «rabbi-yehudah-b-ilai» w e w := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold minimum at *
  grind

end Talmud.NutAndEgg
