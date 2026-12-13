import VerifiedTalmud.Catalog

namespace Talmud.MourningWindow
open Catalog
set_option autoImplicit false

def mourn (p : Person) (d : Nat) := 1 ≤ d ∧ (p=«rabbi-meir» ∧ d ≤ 9 ∨ p=«rabbi-yehudah-b-ilai» ∧ d ≤ 30)

theorem extra (d : Nat) : (mourn «rabbi-yehudah-b-ilai» d ∧ ¬mourn «rabbi-meir» d) ↔ 10 ≤ d ∧ d ≤ 30 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold mourn at *
  grind

theorem last (d : Nat) (h : mourn «rabbi-yehudah-b-ilai» d) : (mourn «rabbi-meir» d ∧ ¬mourn «rabbi-meir» (d+1)) ↔ d=9 := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold mourn at *
  grind

end Talmud.MourningWindow
