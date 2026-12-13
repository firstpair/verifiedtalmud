import VerifiedTalmud.Catalog

namespace Talmud.FoldDeficiency
open Catalog
set_option autoImplicit false

def defect (p : Person) (n m : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (3≤n ∧ m=n+1)

theorem identify (n m : Nat) (h : defect «rabbi-yochanan-b-napacha» n m) : m≥4 ∧ m-n=1 ∧ ¬defect «rabbi-yochanan-b-napacha» n (m+1) := by
  unfold defect at *
  grind

theorem remove (n m k : Nat) (h : defect «rabbi-yochanan-b-napacha» n m) (a : k≤n) : defect «rabbi-yochanan-b-napacha» (n-k) (m-k) ↔ 3+k≤n := by
  unfold defect at *
  grind

end Talmud.FoldDeficiency
