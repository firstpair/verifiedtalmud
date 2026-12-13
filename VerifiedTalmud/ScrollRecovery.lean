import VerifiedTalmud.Catalog

namespace Talmud.ScrollRecovery
open Catalog
set_option autoImplicit false

def roll (p : Person) (h : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (10<h)

theorem fall (h k : Nat) (q : roll «rabbi-yehudah-b-ilai» h) : (¬roll «rabbi-yehudah-b-ilai» (h-k) ↔ h≤10+k) ∧ roll «rabbi-yehudah-b-ilai» (h+k) := by
  unfold roll at *
  grind

theorem boundary (h : Nat) : (roll «rabbi-yehudah-b-ilai» (h+1) ∧ ¬roll «rabbi-yehudah-b-ilai» h) ↔ h=10 := by
  unfold roll at *
  grind

end Talmud.ScrollRecovery
