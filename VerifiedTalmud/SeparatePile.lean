import VerifiedTalmud.Catalog

namespace Talmud.SeparatePile
open Catalog
set_option autoImplicit false

def assembly (p : Person) (a f : Nat) := p=«shmuel-(amora)» ∧ 10≤a+f

theorem shortfall (a f : Nat) (x : a<10) : assembly «shmuel-(amora)» a f ↔ 10-a≤f := by
  unfold assembly at *
  grind

theorem pivotal (a f : Nat) : assembly «shmuel-(amora)» a (f+1) ∧ ¬assembly «shmuel-(amora)» a f ↔ a+f=9 := by
  unfold assembly at *
  grind

end Talmud.SeparatePile
