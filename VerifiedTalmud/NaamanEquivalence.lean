import VerifiedTalmud.Catalog

namespace Talmud.NaamanEquivalence
open Catalog
set_option autoImplicit false

def credit (p : Person) (n r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n≤1 ∧ r≤1 ∧ 1+n+r=2)

theorem need (n : Nat) (h : credit «rabbi-yochanan-b-napacha» n 0) : n=1 ∧ ¬credit «rabbi-yochanan-b-napacha» n 1 := by
  unfold credit at *
  grind

theorem alternatives (n r : Nat) (x : credit «rabbi-yochanan-b-napacha» n r) : (n=1 ↔ r=0) ∧ (r=1 ↔ n=0) := by
  unfold credit at *
  grind

end Talmud.NaamanEquivalence
