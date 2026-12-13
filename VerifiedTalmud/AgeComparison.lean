import VerifiedTalmud.Catalog

namespace Talmud.AgeComparison
open Catalog
set_option autoImplicit false

def supports (p : Person) (y t : Nat) := p=«rabbi-yose-b-kisma» ∧ (y>t)

theorem monotonicity (y t : Nat) (h : supports «rabbi-yose-b-kisma» y t) (f : Nat → Nat) (x : f 2=y) (z : f 3=t) : ¬(f 2≤f 3) ∧ ¬(∀ a b, a≤b → f a≤f b) := by
  unfold supports at h
  refine ⟨by omega, ?_⟩
  intro g
  have k := g 2 3 (by decide)
  omega

theorem qualify (y t : Nat) (x : supports «rabbi-yose-b-kisma» y t) : ¬supports «rabbi-yose-b-kisma» t y ∧ ¬(y=t) ∧ t+1≤y := by
  unfold supports at *
  grind

end Talmud.AgeComparison
