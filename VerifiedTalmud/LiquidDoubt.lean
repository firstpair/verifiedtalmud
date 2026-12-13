import VerifiedTalmud.Catalog

namespace Talmud.LiquidDoubt
open Catalog
set_option autoImplicit false

def liquid (p : Person) (s t : Prop) := p=«rabbi-meir» ∧ s ∧ ¬t ∨ p=«rabbi-yehudah-b-ilai» ∧ s ∧ t

theorem diagnosis (s t : Prop) (x : liquid «rabbi-meir» s t ∨ liquid «rabbi-yehudah-b-ilai» s t) : s ∧ (t ↔ liquid «rabbi-yehudah-b-ilai» s t) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liquid at *
  grind

theorem uniform (s t : Prop) (x : liquid «rabbi-meir» s t ∨ liquid «rabbi-yehudah-b-ilai» s t) : ((s ↔ t) ↔ liquid «rabbi-yehudah-b-ilai» s t) ∧ (¬t → liquid «rabbi-meir» s t) := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold liquid at *
  grind

end Talmud.LiquidDoubt
