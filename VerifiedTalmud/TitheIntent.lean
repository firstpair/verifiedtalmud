import VerifiedTalmud.Catalog

namespace Talmud.TitheIntent
open Catalog
set_option autoImplicit false

def works (p : Person) (i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ i ∨ p=«rabbi-meir» ∧ False

theorem difference (i : Prop) : works «rabbi-yehudah-b-ilai» i ∧ ¬works «rabbi-meir» i ↔ i := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold works at *
  grind

theorem identify (p : Person) (i : Prop) (a : works p i) : p=«rabbi-yehudah-b-ilai» ∧ i ∧ ¬works «rabbi-meir» i := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold works at *
  grind

end Talmud.TitheIntent
