import VerifiedTalmud.Catalog

namespace Talmud.ApprenticeDebt
open Catalog
set_option autoImplicit false

def loan (p : Person) (c k l d : Nat) := p=«rav» ∧ (c<k ∧ c+l=k ∧ d<l)

theorem position (c k l d : Nat) (h : loan «rav» c k l d) : l=k-c ∧ c+d<k := by
  unfold loan at *
  grind

theorem residual (c k l d x : Nat) (h : loan «rav» c k l d) : (l≤d+x ↔ k≤c+d+x) ∧ 0<l-d := by
  unfold loan at *
  grind

end Talmud.ApprenticeDebt
