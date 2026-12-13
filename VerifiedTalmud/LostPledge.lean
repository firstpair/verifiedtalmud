import VerifiedTalmud.Catalog

namespace Talmud.LostPledge
open Catalog
set_option autoImplicit false

def excess (p : Person) (d c : Nat) := if p=«shmuel-(amora)» then d-c else 0

theorem compare (d c : Nat) (h : c<d) : 0<excess «shmuel-(amora)» d c ∧ c+excess «shmuel-(amora)» d c=d := by
  unfold excess at *
  grind

theorem order (d x y : Nat) (h : x≤d) (k : y≤d) : excess «shmuel-(amora)» d x<excess «shmuel-(amora)» d y ↔ y<x := by
  unfold excess at *
  grind

end Talmud.LostPledge
