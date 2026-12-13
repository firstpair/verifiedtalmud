import VerifiedTalmud.Catalog

namespace Talmud.RescuePairs
open Catalog
set_option autoImplicit false

def rescue (p : Person) (n c : Nat) := p=«rabban-gamliel» ∧ (n≤2 ∧ n≤c)

theorem capacity (c : Nat) : (rescue «rabban-gamliel» 2 c ∧ ¬ rescue «rabban-gamliel» 3 c) ↔ 2≤c := by
  unfold rescue at *
  grind

theorem necessary (c : Nat) (h : 2≤c) : (rescue «rabban-gamliel» c c ↔ c≤c) ↔ c=2 := by
  unfold rescue at *
  grind

end Talmud.RescuePairs
