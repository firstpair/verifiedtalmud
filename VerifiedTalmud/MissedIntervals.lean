import VerifiedTalmud.Catalog

namespace Talmud.MissedIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 1:4:1.
MODELING: Compare only the two stated three-period grounds, without treating Yose’s specified cases as exclusive of other grounds. -/

def general (p : Person) (missed : Nat) := p=Person.eliezer ∧ 3≤missed

def specific (p : Person) (missed : Nat) (pregnant : Prop) (nursing : Prop) := p=«rabbi-yose-b-chalafta» ∧ 3≤missed ∧ (pregnant ∨ nursing)

theorem addedCases (missed : Nat) (pregnant : Prop) (nursing : Prop) : general Person.eliezer missed ∧ ¬specific «rabbi-yose-b-chalafta» missed pregnant nursing ↔ 3≤missed ∧ ¬pregnant ∧ ¬nursing := by
  unfold general specific at *
  grind

theorem simultaneousTransition (missed : Nat) (pregnant : Prop) (nursing : Prop) : ¬general Person.eliezer missed ∧ specific «rabbi-yose-b-chalafta» (missed+1) pregnant nursing ↔ missed=2 ∧ (pregnant ∨ nursing) := by
  unfold general specific at *
  grind

end Talmud.MissedIntervals
