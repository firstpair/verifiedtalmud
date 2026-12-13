import VerifiedTalmud.Catalog

namespace Talmud.BridgeOpenings
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 2:4:2.
MODELING: Use Judah’s paired posts or paired beams in Hiyya’s report. Compare against a loose requirement that each side carry either feature. -/

def paired (p : Person) (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((leftPost ∧ rightPost) ∨ (leftBeam ∧ rightBeam))

def loose (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) := (leftPost ∨ leftBeam) ∧ (rightPost ∨ rightBeam)

theorem rejectedMixture (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) : leftPost → ¬leftBeam → (loose leftPost rightPost leftBeam rightBeam ∧ ¬paired «rabbi-yehudah-b-ilai» leftPost rightPost leftBeam rightBeam ↔ rightBeam ∧ ¬rightPost) := by
  unfold paired loose at *
  grind

theorem restoringAgreement (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) : rightPost → rightBeam → (loose leftPost rightPost leftBeam rightBeam ↔ paired «rabbi-yehudah-b-ilai» leftPost rightPost leftBeam rightBeam) := by
  unfold paired loose at *
  grind

end Talmud.BridgeOpenings
