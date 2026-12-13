import VerifiedTalmud.Catalog

namespace Talmud.VowWording
open Catalog
set_option autoImplicit false

/- Compare the endpoints singled out by the quotation. Count persons
   freed from the restriction, with a nonempty group of size n+1. -/
def released (p : Person) (others : Nat) (collective first : Bool) (n : Nat) :=
  p = «rabbi-akiva» ∧ n = if collective || first then others+1 else 1

theorem split (k x y : Nat) (position : Bool)
    (a : released «rabbi-akiva» k true position x)
    (b : released «rabbi-akiva» k false position y) :
    (x ≠ y ↔ position = false ∧ 0 < k) ∧ y ≤ x := by
  have hx := a.2
  have hy := b.2
  cases position <;> simp at hx hy ⊢ <;> omega

theorem recover (k x y : Nat) (a : released «rabbi-akiva» k false true x)
    (b : released «rabbi-akiva» k false false y) : x-y = k := by
  have hx := a.2
  have hy := b.2
  simp at hx hy
  omega

theorem first_blind (k n : Nat) :
    released «rabbi-akiva» k true true n ↔ released «rabbi-akiva» k false true n := by
  simp [released]

end Talmud.VowWording
