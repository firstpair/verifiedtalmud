import VerifiedTalmud.Catalog

namespace Talmud.BeamMarking
open Catalog
set_option autoImplicit false

def pairs (p : Person) (b m n : Nat) := p=«rabbi-yose-b-chalafta» ∧ (b=n+n ∧ m=n+n)

theorem stock (b m n : Nat) (h : pairs «rabbi-yose-b-chalafta» b m n) : m=b ∧ m-n=n := by
  unfold pairs at *
  grind

theorem shortfall (b m n k : Nat) (h : pairs «rabbi-yose-b-chalafta» b m n) (x : k<n) : k+k<m ∧ ¬pairs «rabbi-yose-b-chalafta» b (k+k) n := by
  unfold pairs at *
  grind

end Talmud.BeamMarking
