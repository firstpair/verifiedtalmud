import VerifiedTalmud.Catalog

namespace Talmud.DreamInterpretationConstraint
open Catalog

/- SOURCE: Berakhot 55b:16–17.
MODELING: Suppose the twenty-four different interpretations count once each. Test whether Rava's fit condition is met for every interpretation used to illustrate the dictum. Count as fulfilled here only instances credited under that condition. -/

def episode (fitting : Nat) (other : Nat) (fulfilled : Nat) := fitting+other=24 ∧ fulfilled=24

def condition (p : Person) (fitting : Nat) (fulfilled : Nat) := p=rava ∧ fulfilled≤fitting

theorem fitRequired (fitting : Nat) (other : Nat) (fulfilled : Nat) : episode fitting other fulfilled → condition rava fitting fulfilled → fitting=24 ∧ other=0 := by
  unfold episode condition at *
  grind

theorem lossOfEvidence (fitting : Nat) (other : Nat) (fulfilled : Nat) : fitting+other=24 → other>0 → condition rava fitting fulfilled → fulfilled<24 ∧ 24-fulfilled≥other := by
  unfold condition at *
  grind

end Talmud.DreamInterpretationConstraint
