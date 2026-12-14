import VerifiedTalmud.Catalog

namespace Talmud.LeavenNotice
open Catalog
set_option autoImplicit false

def adequate (p : Person) (s : Prop) (h : Nat) := p=«rav» ∧ (s ∨ 10≤h)

theorem increase (s : Prop) (h d : Nat) : (¬adequate «rav» s h ∧ adequate «rav» s (h+d)) ↔ ¬s ∧ h<10 ∧ 10-h≤d := by
  unfold adequate at *
  grind

theorem least (s : Prop) (h : Nat) (x : ¬adequate «rav» s h) : adequate «rav» s (h+(10-h)) ∧ ¬adequate «rav» s (h+(10-h-1)) := by
  unfold adequate at *
  grind

end Talmud.LeavenNotice
