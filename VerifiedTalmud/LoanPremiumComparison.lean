import VerifiedTalmud.Catalog

namespace Talmud.LoanPremiumComparison
open Catalog
set_option autoImplicit false

def examples (a b c d : Nat) := (a>0 ∧ c>0 ∧ 4*b=5*a ∧ 2*d=3*c)

theorem strict (a b c d : Nat) (x : examples a b c d) : a<b ∧ c<d ∧ b-a<a ∧ d-c<c := by
  unfold examples at *
  grind

theorem relative (a b c d : Nat) (x : examples a b c d) (y : a=c) : d-c=2*(b-a) ∧ b<d := by
  unfold examples at *
  grind

end Talmud.LoanPremiumComparison
