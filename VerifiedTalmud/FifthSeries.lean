import VerifiedTalmud.Catalog

namespace Talmud.FifthSeries
open Catalog
set_option autoImplicit false

def step (p : Person) (unit before after : Nat) :=
  p = «rava» ∧ unit ≤ before ∧ after < before

theorem bound (a b c u : Nat) (h : step «rava» u a b) (j : step «rava» u b c) :
    u+1 ≤ a ∧ c+2 ≤ a := by
  unfold step at *
  grind

theorem halt (b u : Nat) :
    (¬∃ c, step «rava» u b c) ↔ b < u ∨ b = 0 := by
  constructor
  · intro no
    by_cases low : b < u
    · exact Or.inl low
    · right
      apply Classical.byContradiction
      intro pos
      exact no ⟨0,rfl,by omega,by omega⟩
  · rintro h₁ ⟨c,_,x,y⟩
    omega

end Talmud.FifthSeries
