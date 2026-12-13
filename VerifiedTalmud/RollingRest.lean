import VerifiedTalmud.Catalog

namespace Talmud.RollingRest
open Catalog
set_option autoImplicit false

def rest (p : Person) (r : Prop) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (r ∧ 4≤n)

theorem wind (r : Prop) (n k : Nat) (x : n<4) : rest «rabbi-yochanan-b-napacha» r (n+k) ↔ r ∧ 4-n≤k := by
  unfold rest at *
  grind

theorem reverse (n k : Nat) (h : rest «rabbi-yochanan-b-napacha» True n) : ¬ rest «rabbi-yochanan-b-napacha» True (n-k) ↔ n-4<k := by
  unfold rest at *
  grind

end Talmud.RollingRest
