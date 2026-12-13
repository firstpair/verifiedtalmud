import VerifiedTalmud.Catalog

namespace Talmud.VowPanelSize
open Catalog
set_option autoImplicit false

def qualified (p : Person) (s h : Nat) := p=«rabbi-yehudah-b-ilai» ∧ s+h=3 ∧ s≥1

theorem others (s h : Nat) (x : qualified «rabbi-yehudah-b-ilai» s h) : h≤2 ∧ (h=2 ↔ s=1) := by
  unfold qualified at *
  grind

theorem replacement (s h : Nat) (x : qualified «rabbi-yehudah-b-ilai» s h) : qualified «rabbi-yehudah-b-ilai» (s-1) (h+1) ↔ h<2 := by
  unfold qualified at *
  grind

end Talmud.VowPanelSize
