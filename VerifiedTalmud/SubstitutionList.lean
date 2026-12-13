import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionList
open Catalog
set_option autoImplicit false

def count (p : Person) (o r : Nat) := p=«shmuel-(amora)» ∧ o≤5 ∧ 5-o+r=5

theorem balance (o r : Nat) (h : count «shmuel-(amora)» o r) : r=o ∧ r≤5 := by
  unfold count at *
  grind

theorem single (r : Nat) : count «shmuel-(amora)» 1 r ↔ r=1 := by
  unfold count at *
  grind

end Talmud.SubstitutionList
