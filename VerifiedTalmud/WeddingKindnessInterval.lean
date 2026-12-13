import VerifiedTalmud.Catalog

namespace Talmud.WeddingKindnessInterval
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:1:7.
MODELING: Treat the earlier complaints about Samuel bar Isaac and the reported funeral signs as a narrative sequence. Measure the three-hour interval from the funeral event, without claiming a historical clock. -/

def account (p : Person) (criticism : Nat) (death : Nat) (stormEnd : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ criticism<death ∧ stormEnd=death+3

theorem twoStages (criticism : Nat) (death : Nat) (stormEnd : Nat) : account «rabbi-shmuel-b-yitzhak» criticism death stormEnd → 3<stormEnd-criticism := by
  unfold account at *
  grind

theorem separatingTheIntervals (criticism : Nat) (death : Nat) (stormEnd : Nat) (hours : Nat) : account «rabbi-shmuel-b-yitzhak» criticism death stormEnd → hours=stormEnd-criticism → hours-3=death-criticism := by
  unfold account at *
  grind

end Talmud.WeddingKindnessInterval
