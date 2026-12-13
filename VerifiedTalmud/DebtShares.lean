import VerifiedTalmud.Catalog

namespace Talmud.DebtShares
open Catalog
set_option autoImplicit false

def remaining (p : Person) (t g b : Nat) := p=«shmuel-(amora)» ∧ (50+2*b=t ∧ b=3*g)

theorem twoHundred (g b : Nat) (h : remaining «shmuel-(amora)» 200 g b) : g=25 ∧ b=75 ∧ 2*b=3*50 := by
  unfold remaining at *
  grind

theorem third (g b c : Nat) (h : remaining «shmuel-(amora)» 200 g b) (k : 50+100+c=300) : c=6*g ∧ c=2*b ∧ c-b=75 := by
  unfold remaining at *
  grind

end Talmud.DebtShares
