import VerifiedTalmud.Catalog

namespace Talmud.CrumbAppearance
open Catalog
set_option autoImplicit false

def small (p : Person) (u x : Nat) (b : Prop) := p=«rava» ∧ x<u ∧ b

theorem resize (u x d : Nat) (b : Prop) (h : small «rava» u x b) : ¬small «rava» u (x+d) b ↔ u-x≤d := by
  unfold small at *
  grind

theorem pair (u x y : Nat) (a b : Prop) : small «rava» u (max x y) (a ∧ b) ↔ small «rava» u x a ∧ small «rava» u y b := by
  unfold small
  rcases Nat.le_total x y with h|h
  · rw [Nat.max_eq_right h]
    grind
  · rw [Nat.max_eq_left h]
    grind

end Talmud.CrumbAppearance
