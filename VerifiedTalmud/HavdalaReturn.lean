import VerifiedTalmud.Catalog

namespace Talmud.HavdalaReturn
open Catalog
set_option autoImplicit false

def locus (p : Person) (n : Nat) (a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (n<3 ∧ (a ↔ n≠1))

theorem sequence (n m : Nat) (a b : Prop) (h : locus «rabbi-yochanan-b-napacha» n a) (k : locus «rabbi-yochanan-b-napacha» m b) (e : m=n+1) : a ↔ ¬b := by
  unfold locus at *
  grind

theorem ambiguity (n m : Nat) (a : Prop) (h : locus «rabbi-yochanan-b-napacha» n a) (k : locus «rabbi-yochanan-b-napacha» m a) (e : n<m) : a ∧ n=0 ∧ m=2 := by
  unfold locus at *
  grind

end Talmud.HavdalaReturn
