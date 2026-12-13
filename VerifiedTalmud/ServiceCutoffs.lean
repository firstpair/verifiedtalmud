import VerifiedTalmud.Catalog

namespace Talmud.ServiceCutoffs
open Catalog
set_option autoImplicit false

def upper (p : Person) (h : Nat) (m u : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((m ↔ h≤4) ∧ (u ↔ h≤7))

theorem asymmetry (h : Nat) (m u : Prop) (x : upper «rabbi-yehudah-b-ilai» h m u) : (m → u) ∧ (u ∧ ¬m ↔ 4<h ∧ h≤7) := by
  unfold upper at *
  grind

theorem translate (h : Nat) (m u a b : Prop) (x : upper «rabbi-yehudah-b-ilai» h m u) (y : upper «rabbi-yehudah-b-ilai» (h+3) a b) : (m ↔ b) ∧ (a → u) := by
  unfold upper at *
  grind

end Talmud.ServiceCutoffs
