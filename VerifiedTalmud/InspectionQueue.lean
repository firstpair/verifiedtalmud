import VerifiedTalmud.Catalog

namespace Talmud.InspectionQueue
open Catalog
set_option autoImplicit false

def inspection (p : Person) (a d : Nat) (i : Prop) := p=«yochanan-ben-bag-bag» ∧ ((i ∧ a+3≤d) ∨ (¬i ∧ a+4≤d))

theorem deadline (a d : Nat) : (inspection «yochanan-ben-bag-bag» a d True ∧ ¬inspection «yochanan-ben-bag-bag» a d False) ↔ d=a+3 := by
  unfold inspection at *
  grind

theorem overlap (a d k : Nat) : (inspection «yochanan-ben-bag-bag» (a+k) d True ↔ inspection «yochanan-ben-bag-bag» (a+k) (d+1) False) ∧ (inspection «yochanan-ben-bag-bag» (a+k) d False → inspection «yochanan-ben-bag-bag» a d True) := by
  unfold inspection at *
  grind

end Talmud.InspectionQueue
