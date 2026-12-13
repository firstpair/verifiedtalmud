import VerifiedTalmud.Catalog

namespace Talmud.NeckSeal
open Catalog
set_option autoImplicit false

def permit (p : Person) (n m : Prop) := p=«shmuel-(amora)» ∧ n ∧ m

theorem maker (n m : Prop) : permit «shmuel-(amora)» n m ∧ ¬permit «shmuel-(amora)» n (¬m) ↔ n ∧ m := by
  unfold permit at *
  grind

theorem swap (n m : Prop) (h : permit «shmuel-(amora)» n m) : n ∧ ¬permit «shmuel-(amora)» (¬n) m ∧ ¬permit «shmuel-(amora)» n (¬m) := by
  unfold permit at *
  grind

end Talmud.NeckSeal
