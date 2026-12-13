import VerifiedTalmud.Catalog

namespace Talmud.DoorstepCount
open Catalog
set_option autoImplicit false

def support (p : Person) (a t : Prop) (n : Nat) := p=«rabbi-yirmeyah» ∧ ((t ∧ n=1+2+1 ∨ ¬t ∧ n=1+2) ∧ (a → 0<n))

theorem agreement (a t : Prop) (n : Nat) (x : support «rabbi-yirmeyah» a t n) : support «rabbi-yirmeyah» True t n ∧ 3≤n ∧ n≤4 := by
  unfold support at *
  grind

theorem independence (t : Prop) (n : Nat) : (support «rabbi-yirmeyah» True t n ↔ support «rabbi-yirmeyah» False t n) ∧ (support «rabbi-yirmeyah» True t n → (n=4 ↔ t)) := by
  unfold support at *
  grind

end Talmud.DoorstepCount
