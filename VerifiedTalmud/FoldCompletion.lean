import VerifiedTalmud.Catalog

namespace Talmud.FoldCompletion
open Catalog
set_option autoImplicit false

def completion (p : Person) (k w : Nat) (r : Prop) := p=«rabbi-akiva» ∧ ((k=3 ∧ w=2 → r))

theorem gap (k w : Nat) (x : completion «rabbi-akiva» k w False) (h : k=w+1) : w≠2 ∧ (2≤w → 4≤k) := by
  unfold completion at *
  grind

theorem larger (n : Nat) : (completion «rabbi-akiva» (n+3) (n+2) True ∧ completion «rabbi-akiva» (n+3) (n+2) False) ↔ n>0 := by
  unfold completion at *
  grind

end Talmud.FoldCompletion
