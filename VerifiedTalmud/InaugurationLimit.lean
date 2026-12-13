import VerifiedTalmud.Catalog

namespace Talmud.InaugurationLimit
open Catalog

/- SOURCE: Zevachim 102a:8.
MODELING: Compare the two accounts of Moses’ priesthood during his lifetime, counting from day one. Descendant tests a claim through his line, excluded in both models. -/

def shortTerm (p : Person) (day : Nat) (descendant : Prop) := p=«moses» ∧ ¬descendant ∧ 1≤day ∧ day≤7

def personal (p : Person) (day : Nat) (descendant : Prop) := p=«moses» ∧ ¬descendant ∧ 1≤day

theorem divergence (day : Nat) (descendant : Prop) : personal «moses» day descendant ∧ ¬shortTerm «moses» day descendant ↔ ¬descendant ∧ day≥8 := by
  unfold shortTerm personal at *
  grind

theorem boundaryTransition (day : Nat) (descendant : Prop) : shortTerm «moses» day descendant ∧ ¬shortTerm «moses» (day+1) descendant ↔ ¬descendant ∧ day=7 := by
  unfold shortTerm at *
  grind

end Talmud.InaugurationLimit
