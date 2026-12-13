import VerifiedTalmud.Catalog

namespace Talmud.OxTeamGap
open Catalog
set_option autoImplicit false

def gap (p : Person) (w g : Nat) := (p=«rabbi-meir» ∧ g≤6*w) ∨ (p=«rabbi-yehudah-b-ilai» ∧ g≤8*w)

theorem different (w g : Nat) : gap «rabbi-yehudah-b-ilai» w g ∧ ¬gap «rabbi-meir» w g ↔ 6*w<g ∧ g≤8*w := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold gap at *
  grind

theorem slack (w g : Nat) (x : gap «rabbi-meir» w g) : 8*w-g=2*w+(6*w-g) ∧ gap «rabbi-yehudah-b-ilai» w g := by
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold gap at *
  grind

end Talmud.OxTeamGap
