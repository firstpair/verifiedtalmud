import VerifiedTalmud.Catalog

namespace Talmud.CreationWindow
open Catalog
set_option autoImplicit false

def scope (p : Person) (c a t : Nat) (s : Prop) := p=«rabbi-levi» ∧ (¬s ∧ c≤a ∧ a≤t)

theorem combine (c a t u : Nat) (s : Prop) (h : scope «rabbi-levi» c a t s) (x : t≤u) : scope «rabbi-levi» c a u s ∧ scope «rabbi-levi» c t u s := by
  unfold scope at *
  grind

theorem back (c a t : Nat) (s : Prop) (x : scope «rabbi-levi» c a t s) (y : 0<c) : ¬scope «rabbi-levi» c (a-1) t s ↔ a=c := by
  unfold scope at *
  grind

end Talmud.CreationWindow
