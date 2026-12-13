import VerifiedTalmud.Catalog

namespace Talmud.HallSequences
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:3:7.
MODELING: Abbahu leaves attribution of the two sequences between Yohanan and Lakish open. Use distinct event times and test delay of dedication only. -/

def orderOptions (p : Person) (buildTime : Nat) (dedicationTime : Nat) := p=«rabbi-abahu» ∧ (buildTime<dedicationTime ∨ dedicationTime<buildTime)

theorem simultaneityGap (buildTime : Nat) (dedicationTime : Nat) : ¬orderOptions «rabbi-abahu» buildTime dedicationTime ↔ buildTime=dedicationTime := by
  unfold orderOptions at *
  grind

theorem delayingDedication (buildTime : Nat) (dedicationTime : Nat) (delay : Nat) : dedicationTime<buildTime → (¬orderOptions «rabbi-abahu» buildTime (dedicationTime+delay) ↔ delay=buildTime-dedicationTime) := by
  unfold orderOptions at *
  grind

end Talmud.HallSequences
