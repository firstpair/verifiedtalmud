import VerifiedTalmud.Catalog

namespace Talmud.FigPriority
open Catalog
set_option autoImplicit false

def figs (p : Person) (f s c : Nat) := p=«rava» ∧ ((f=2 ∧ s=2 ∨ f=3 ∧ s=1) ∧ c=s)

theorem tradeoff (f s c : Nat) (x : figs «rava» f s c) : f≥2 ∧ f+c=4 ∧ (c=1 ↔ f=3) := by
  unfold figs at *
  grind

theorem comparison (f s c a b k : Nat) (x : figs «rava» f s c) (y : figs «rava» a b k) : (c<k ↔ f>a) ∧ (c<k → f-a=1 ∧ k-c=1) := by
  unfold figs at *
  grind

end Talmud.FigPriority
