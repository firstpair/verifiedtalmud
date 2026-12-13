import VerifiedTalmud.Catalog

namespace Talmud.UpperGullet
open Catalog
set_option autoImplicit false

def defect (p : Person) (n t : Nat) := n≤t ∧ (p=«rav» ∧ 0<n ∨ p=«shmuel-(amora)» ∧ t<n+n)

theorem gap (n t : Nat) : (defect «rav» n t ∧ ¬defect «shmuel-(amora)» n t) ↔ 0<n ∧ n+n≤t := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold defect at *
  grind

theorem unique (t : Nat) (h : t>0) : (defect «rav» 1 t ↔ defect «shmuel-(amora)» 1 t) ↔ t=1 := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold defect at *
  grind

end Talmud.UpperGullet
