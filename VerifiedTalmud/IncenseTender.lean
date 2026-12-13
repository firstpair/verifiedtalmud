import VerifiedTalmud.Catalog

namespace Talmud.IncenseTender
open Catalog
set_option autoImplicit false

def transfer (p : Person) (done : Prop) (v x : Nat) := p=«shmuel-(amora)» ∧ 0<x ∧ (done ∨ v≤x)

theorem divide (v x : Nat) : transfer «shmuel-(amora)» True v x ∧ ¬transfer «shmuel-(amora)» False v x ↔ 0<x ∧ x<v := by
  unfold transfer at *
  grind

theorem repair (v x k : Nat) (a : transfer «shmuel-(amora)» True v x) : transfer «shmuel-(amora)» False v (x+k) ↔ v-x≤k := by
  unfold transfer at *
  grind

end Talmud.IncenseTender
