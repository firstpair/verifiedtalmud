import VerifiedTalmud.Catalog

namespace Talmud.RoyalSupport
open Catalog
set_option autoImplicit false

def cases (p : Person) (s d : Nat) := p=«rav-huna» ∧ (s=1 ∧ d=2)

theorem threshold (s d k : Nat) (x : cases «rav-huna» s d) : ¬(k≤s ∧ d<k) ∧ (s<k ∧ k≤d ↔ k=2) := by
  unfold cases at *
  grind

theorem separate (s d : Nat) (h : cases «rav-huna» s d) (f : Nat → Prop) (a : f s) (b : ¬f d) : ¬(∀ m n, m≤n → f m → f n) := by
  intro g
  exact b (g s d (by unfold cases at h; omega) a)

end Talmud.RoyalSupport
