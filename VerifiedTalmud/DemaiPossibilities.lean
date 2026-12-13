import VerifiedTalmud.Catalog

namespace Talmud.DemaiPossibilities
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:20.
MODELING: Take Abbahu's two possibilities as live alternatives rather than simultaneous facts. In a two-state model let conclusive evidence exclude only the opposing possibility. -/

def uncertain (p : Person) (repaired : Prop) (unrepaired : Prop) := p=«rabbi-abahu» ∧ repaired ∧ unrepaired

def evidence (repaired : Prop) (unrepaired : Prop) (proofFor : Prop) (proofAgainst : Prop) := (repaired ↔ ¬proofAgainst) ∧ (unrepaired ↔ ¬proofFor)

theorem whichEvidenceLeavesDoubt (repaired : Prop) (unrepaired : Prop) (proofFor : Prop) (proofAgainst : Prop) : evidence repaired unrepaired proofFor proofAgainst → (uncertain «rabbi-abahu» repaired unrepaired ↔ ¬proofFor ∧ ¬proofAgainst) := by
  unfold uncertain evidence at *
  grind

theorem uniqueSurvivingPossibility (repaired : Prop) (unrepaired : Prop) (proofFor : Prop) (proofAgainst : Prop) : evidence repaired unrepaired proofFor proofAgainst → ¬(proofFor ∧ proofAgainst) → (¬uncertain «rabbi-abahu» repaired unrepaired ↔ ¬(repaired ↔ unrepaired)) := by
  unfold uncertain evidence at *
  grind

end Talmud.DemaiPossibilities
