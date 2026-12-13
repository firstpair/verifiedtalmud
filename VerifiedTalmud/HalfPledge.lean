import VerifiedTalmud.Catalog

namespace Talmud.HalfPledge
open Catalog
set_option autoImplicit false

def pledge (p : Person) (w h : Nat) := p=«shimon-bar-yochai» ∧ (w=h+h ∧ 0<h)

theorem residual (w h : Nat) (x : pledge «shimon-bar-yochai» w h) : w-h=h ∧ 0<w-h ∧ h<w := by
  unfold pledge at *
  grind

theorem uniqueness (w h k : Nat) (x : pledge «shimon-bar-yochai» w h) : (w=k+k ↔ k=h) ∧ ¬pledge «shimon-bar-yochai» w (h+1) := by
  unfold pledge at *
  grind

end Talmud.HalfPledge
