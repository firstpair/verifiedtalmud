import VerifiedTalmud.Catalog

namespace Talmud.HallelStarts
open Catalog
set_option autoImplicit false

def included (p : Person) (s : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ 136≤s ∨ p=«rabbi-yochanan-b-napacha» ∧ 134≤s) ∧ s<137

theorem core (s : Nat) : (included «rabbi-yehudah-b-ilai» s ∧ included «rabbi-yochanan-b-napacha» s) ↔ s=136 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold included at *
  grind

theorem extension (s : Nat) : (included «rabbi-yochanan-b-napacha» s ∧ ¬included «rabbi-yehudah-b-ilai» s) ↔ s=134 ∨ s=135 := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold included at *
  grind

end Talmud.HallelStarts
