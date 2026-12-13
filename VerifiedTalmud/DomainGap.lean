import VerifiedTalmud.Catalog

namespace Talmud.DomainGap
open Catalog

/- SOURCE: Berakhot 25b:23.
MODELING: Use Rava’s integer handbreadth boundaries. Unresolved means within the scope of Yosef’s unanswered question, not an adverse ruling. -/

def attached (p : Person) (height : Nat) := p=rava ∧ height<3

def distinctCase (p : Person) (height : Nat) := p=rava ∧ height≥10

def openBand (p : Person) (height : Nat) := p=«rav-yosef-b-chiyya» ∧ 3≤height ∧ height<10

theorem partition (height : Nat) : openBand «rav-yosef-b-chiyya» height ↔ ¬attached rava height ∧ ¬distinctCase rava height := by
  unfold attached distinctCase openBand at *
  grind

theorem oneStepChanges (height : Nat) : ¬(openBand «rav-yosef-b-chiyya» height ↔ openBand «rav-yosef-b-chiyya» (height+1)) ↔ height=2 ∨ height=9 := by
  unfold openBand at *
  grind

end Talmud.DomainGap
