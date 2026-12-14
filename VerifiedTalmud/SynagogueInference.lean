import VerifiedTalmud.Catalog

namespace Talmud.SynagogueInference
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:1:10.
MODELING: Distinguish the two implications using the same verse. Associate only the second with the explicitly titled Rav Huna. Praying behind the synagogue does not logically assert lifelong nonattendance. -/

def status (behind : Prop) (called : Prop) := behind → called

def entryRule (p : Person) (now : Prop) (future : Prop) := p=«rav-huna» ∧ (¬now → ¬future)

theorem necessaryCondition (now : Prop) (future : Prop) : entryRule «rav-huna» now future → future → now := by
  unfold entryRule at *
  grind

theorem noCombinedExclusion (now : Prop) (future : Prop) (behind : Prop) (called : Prop) : (status behind called ∧ entryRule «rav-huna» now future ∧ behind ∧ future) ↔ (behind ∧ called ∧ future ∧ now) := by
  unfold status entryRule at *
  grind

end Talmud.SynagogueInference
