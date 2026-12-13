import VerifiedTalmud.Catalog

namespace Talmud.LaterKnowledge
open Catalog

/- SOURCE: Horayot 10b:12.
MODELING: The dotted letter is read as denying Lot's awareness at the earlier moment but affirming it later. Compare the objection about past conduct with the prospective argument about drinking the following evening. -/

def sequence (p : Person) (earlier : Prop) (later : Prop) := p=«lot» ∧ ¬earlier ∧ later

def prospective (later : Prop) (abstained : Prop) := later → abstained

theorem consequencesOfNewInformation (earlier : Prop) (later : Prop) (abstained : Prop) : sequence «lot» earlier later → (¬prospective later abstained ↔ ¬earlier ∧ ¬abstained) := by
  unfold sequence prospective at *
  grind

theorem differenceInTime (earlier : Prop) (later : Prop) (abstained : Prop) : sequence «lot» earlier later → (¬((earlier → abstained) ↔ prospective later abstained) ↔ ¬abstained) := by
  unfold sequence prospective at *
  grind

end Talmud.LaterKnowledge
