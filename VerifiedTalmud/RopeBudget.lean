import VerifiedTalmud.Catalog

namespace Talmud.RopeBudget
open Catalog
set_option autoImplicit false

def partition (p : Person) (a b c d u : Nat) := p=«abaye» ∧ (0<u ∧ a<3*u ∧ b<3*u ∧ c<4*u ∧ a+b+c+d=10*u)

theorem necessity (a b c d u : Nat) (x : partition «abaye» a b c d u) (y : c<3*u) : u<d ∧ d≥u+3 := by
  unfold partition at *
  grind

theorem counter (u : Nat) (x : 3≤u) : partition «abaye» (3*u-1) (3*u-1) (4*u-1) 3 u ∧ 3≤u ∧ 4*u-1<6*u := by
  unfold partition at *
  grind

end Talmud.RopeBudget
