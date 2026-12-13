import VerifiedTalmud.Catalog

namespace Talmud.ConsultationTen
open Catalog
set_option autoImplicit false

def consultants (p : Person) (n s : Nat) := (p=«rav-huna» ∨ p=«rav-ashi») ∧ n=10 ∧ s=n+1

theorem distribution (n s b q : Nat) (x : consultants «rav-huna» n s) (y : b=s*q) (k : 0<b) : q<b ∧ b-q=n*q := by
  have distinct : «rav-huna» ≠ «rav-ashi» := by decide
  unfold consultants at *
  grind

theorem common (n s a b q r : Nat) (x : consultants «rav-huna» n s) (y : consultants «rav-ashi» a b) (k : s*q=b*r) : q=r ∧ b=s ∧ n=a := by
  have distinct : «rav-huna» ≠ «rav-ashi» := by decide
  unfold consultants at *
  grind

end Talmud.ConsultationTen
