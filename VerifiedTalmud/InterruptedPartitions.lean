import VerifiedTalmud.Catalog

namespace Talmud.InterruptedPartitions
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 9:3:2.
MODELING: Rav’s final report requires removal on both sides and a level condition. Compare only those structural qualifications with the earlier bilateral removal condition. Do not equate the earlier four-unit measure with levelness. -/

def finalRule (p : Person) (leftGap : Prop) (rightGap : Prop) (level : Prop) (qualifies : Prop) := p=rav ∧ (qualifies → leftGap ∧ rightGap ∧ level)

def bilateral (leftGap : Prop) (rightGap : Prop) (qualifies : Prop) := qualifies → leftGap ∧ rightGap

theorem newExclusion (leftGap : Prop) (rightGap : Prop) (level : Prop) (qualifies : Prop) : bilateral leftGap rightGap qualifies ∧ ¬finalRule rav leftGap rightGap level qualifies ↔ qualifies ∧ leftGap ∧ rightGap ∧ ¬level := by
  unfold finalRule bilateral at *
  grind

theorem necessaryOnly (leftGap : Prop) (rightGap : Prop) (level : Prop) : leftGap → rightGap → level → finalRule rav leftGap rightGap level True ∧ finalRule rav leftGap rightGap level False := by
  unfold finalRule at *
  grind

end Talmud.InterruptedPartitions
