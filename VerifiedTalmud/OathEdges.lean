import VerifiedTalmud.Catalog

namespace Talmud.OathEdges
open Catalog
set_option autoImplicit false

def oaths (p : Person) (n k a b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<n ∧ (k=1 ∧ a=n ∨ k=2 ∧ a=2*n) ∧ b=1)

theorem compare (n k a b : Nat) (x : oaths «rabbi-yochanan-b-napacha» n k a b) : (a=b ↔ n=1 ∧ k=1) ∧ b≤a := by
  unfold oaths at *
  grind

theorem five (a b u v : Nat) (x : oaths «rabbi-yochanan-b-napacha» 5 1 a b) (y : oaths «rabbi-yochanan-b-napacha» 5 2 u v) : u-a=5 ∧ b=v ∧ u=10 := by
  unfold oaths at *
  grind

end Talmud.OathEdges
