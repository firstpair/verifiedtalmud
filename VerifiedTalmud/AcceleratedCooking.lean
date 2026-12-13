import VerifiedTalmud.Catalog

namespace Talmud.AcceleratedCooking
open Catalog
set_option autoImplicit false

def faster (p : Person) (a b : Nat) := p=«shmuel-(amora)» ∧ (0<b ∧ b<a)

theorem distinguish (a b t : Nat) (x : faster «shmuel-(amora)» a b) : (b≤t ∧ ¬a≤t) ↔ (b≤t ∧ t-b<a-b) := by
  unfold faster at *
  grind

theorem actual (t : Nat) : (faster «shmuel-(amora)» 2 1 ∧ 1≤t ∧ t<2) ↔ t=1 := by
  unfold faster at *
  grind

end Talmud.AcceleratedCooking
