import VerifiedTalmud.Catalog

namespace Talmud.DirectionalWriting
open Catalog
set_option autoImplicit false

def same (p : Person) (u v : Nat) := p=«rabbi-simon» ∧ (u/2=v/2)

theorem merge (a b : Nat) : same «rabbi-simon» (2*a) (2*b+1) ↔ a=b := by
  unfold same at *
  grind

theorem ambiguity (u v : Nat) (h : same «rabbi-simon» u v) : u≤v+1 ∧ v≤u+1 ∧ same «rabbi-simon» u (2*(v/2)) := by
  unfold same at *
  grind

end Talmud.DirectionalWriting
