import VerifiedTalmud.Catalog

namespace Talmud.HallelRepetitionRange
open Catalog

/- SOURCE: Pesachim 119b:3.
MODELING: Follow Abaye's interpretation that the additions are repetitions. Use inclusive numbered verses and let the base count include all utterances before adding one repetition per verse in the specified additional range. -/

def rangeCount (p : Person) (firstVerse : Nat) (lastVerse : Nat) (extra : Nat) := p=abaye ∧ firstVerse≤lastVerse ∧ extra+firstVerse=lastVerse+1

def utterances (extra : Nat) (baseCount : Nat) (total : Nat) := total=baseCount+extra

theorem nonemptyIncrease (firstVerse : Nat) (lastVerse : Nat) (extra : Nat) (baseCount : Nat) (total : Nat) : rangeCount abaye firstVerse lastVerse extra → utterances extra baseCount total → baseCount<total ∧ (total=baseCount+1 ↔ firstVerse=lastVerse) := by
  unfold rangeCount utterances at *
  grind

theorem earlierStartingPoint (firstVerse : Nat) (lastVerse : Nat) (extra : Nat) (baseCount : Nat) (total : Nat) : rangeCount abaye firstVerse lastVerse extra → utterances extra baseCount total → 0<firstVerse → rangeCount abaye (firstVerse-1) lastVerse (extra+1) ∧ utterances (extra+1) baseCount (total+1) := by
  unfold rangeCount utterances at *
  grind

end Talmud.HallelRepetitionRange
