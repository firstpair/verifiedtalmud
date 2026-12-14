import VerifiedTalmud.Catalog

namespace Talmud.JosephRelativeYears
open Catalog
set_option autoImplicit false

def precedes (p : Person) (j b : Nat) := p=«joseph» ∧ (j<b)

theorem earliest (j a b : Nat) (x : precedes «joseph» j a) (y : precedes «joseph» j b) : precedes «joseph» j (min a b) ∧ max a b-j≥min a b-j := by
  unfold precedes at *
  grind

theorem age_limit (j a b : Nat) (x : precedes «joseph» j b) (h : a≤j) (c : Nat) (k : c≤a) : j-a<b-c ∧ b-c-(j-a)=b-j+(a-c) := by
  unfold precedes at *
  grind

end Talmud.JosephRelativeYears
