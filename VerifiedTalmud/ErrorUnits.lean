import VerifiedTalmud.Catalog

namespace Talmud.ErrorUnits
open Catalog
set_option autoImplicit false

def errors (p : Person) (n k a : Nat) := p=«rav-nachman-b-yaakov» ∧ (0<n ∧ k≤n ∧ (k=1 ∨ k=n) ∧ a=k)

theorem diagnose (n k a : Nat) (x : errors «rav-nachman-b-yaakov» n k a) (q : 1<a) : k=n ∧ a=n ∧ ¬errors «rav-nachman-b-yaakov» n 1 a := by
  unfold errors at *
  grind

theorem gap (n a b : Nat) (x : errors «rav-nachman-b-yaakov» n 1 a) (y : errors «rav-nachman-b-yaakov» n n b) : b-a=n-1 ∧ (a=b ↔ n=1) := by
  unfold errors at *
  grind

end Talmud.ErrorUnits
