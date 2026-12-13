import VerifiedTalmud.Catalog

namespace Talmud.WholeDaysQuestion
open Catalog
set_option autoImplicit false

def elapsed (p : Person) (d h e : Nat) := p=«shmuel-(amora)» ∧ (7*24+h≤24*d+e)

theorem border (h e : Nat) (a : h<24) (b : e<24) : (elapsed «shmuel-(amora)» 7 h e ↔ h≤e) ∧ ¬ elapsed «shmuel-(amora)» 6 h e ∧ elapsed «shmuel-(amora)» 8 h 0 := by
  unfold elapsed at *
  grind

theorem later (d h e : Nat) (x : 7<d) (a : h<24) : elapsed «shmuel-(amora)» d h e ∧ elapsed «shmuel-(amora)» d h 0 := by
  unfold elapsed at *
  grind

end Talmud.WholeDaysQuestion
