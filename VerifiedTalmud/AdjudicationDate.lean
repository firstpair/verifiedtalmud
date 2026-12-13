import VerifiedTalmud.Catalog

namespace Talmud.AdjudicationDate
open Catalog
set_option autoImplicit false

def award (p : Person) (w c j : Nat) := p=«rabbi-akiva» ∧ (j=c ∧ w≤c)

theorem higher (w c j : Nat) (x : award «rabbi-akiva» w c j) (h : w<c) : w<j ∧ j-w=c-w := by
  unfold award at *
  grind

theorem sameAward (w v c j : Nat) (x : award «rabbi-akiva» w c j) (h : v≤w) : award «rabbi-akiva» v c j ∧ (j=v ↔ v=w ∧ w=c) := by
  unfold award at *
  grind

end Talmud.AdjudicationDate
