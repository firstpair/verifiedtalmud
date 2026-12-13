import VerifiedTalmud.Catalog

namespace Talmud.CycleTiming
open Catalog

/- SOURCE: Niddah 4b:16–17.
MODELING: Restrict to the fixed-cycle rationale alone. Rabbi Dosa's unqualified wording is compared with the sages' proposed agreement at the expected time. -/

def dosa (p : Person) (fixedCycle : Prop) := p=«rabbi-dosa» ∧ fixedCycle

def sages (fixedCycle : Prop) (onTime : Prop) := fixedCycle ∧ onTime

theorem offSchedule (fixedCycle : Prop) (onTime : Prop) : ¬(dosa «rabbi-dosa» fixedCycle ↔ sages fixedCycle onTime) ↔ fixedCycle ∧ ¬onTime := by
  unfold dosa sages at *
  grind

theorem anonymousTeaching (fixedCycle : Prop) (onTime : Prop) : onTime → (dosa «rabbi-dosa» fixedCycle ↔ sages fixedCycle onTime) := by
  unfold dosa sages at *
  grind

end Talmud.CycleTiming
