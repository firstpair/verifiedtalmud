import VerifiedTalmud.Catalog

namespace Talmud.RestraintOrder
open Catalog
set_option autoImplicit false

def ranks (p : Person) (j b l : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (j<b ∧ b<l)

theorem chain (j b l : Nat) (x : ranks «rabbi-yochanan-b-napacha» j b l) : j+2≤l ∧ l-j=(l-b)+(b-j) := by
  unfold ranks at *
  grind

theorem tight (j b l : Nat) (x : ranks «rabbi-yochanan-b-napacha» j b l) : (l=j+2 ↔ b=j+1 ∧ l=b+1) := by
  unfold ranks at *
  grind

end Talmud.RestraintOrder
