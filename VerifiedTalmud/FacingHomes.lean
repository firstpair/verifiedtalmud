import VerifiedTalmud.Catalog

namespace Talmud.FacingHomes
open Catalog

/- SOURCE: Eruvin 12b:9–11.
MODELING: Rabbi Yehuda's two paired alternatives subject to the supplied two-wall rationale. Mixed markers are outside the two explicit patterns. -/

def pairs (p : Person) (twoWalls : Prop) (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) := p=«rabbi-yehudah-b-ilai» ∧ twoWalls ∧ ((leftPost ∧ rightPost) ∨ (leftBeam ∧ rightBeam))

def eitherSide (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) := (leftPost ∨ leftBeam) ∧ (rightPost ∨ rightBeam)

theorem necessarySideCoverage (twoWalls : Prop) (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) : pairs «rabbi-yehudah-b-ilai» twoWalls leftPost rightPost leftBeam rightBeam → eitherSide leftPost rightPost leftBeam rightBeam := by
  unfold pairs eitherSide at *
  grind

theorem mixedMarkers (twoWalls : Prop) (leftPost : Prop) (rightPost : Prop) (leftBeam : Prop) (rightBeam : Prop) : leftPost → ¬leftBeam → rightBeam → ¬rightPost → eitherSide leftPost rightPost leftBeam rightBeam ∧ ¬pairs «rabbi-yehudah-b-ilai» twoWalls leftPost rightPost leftBeam rightBeam := by
  unfold pairs eitherSide at *
  grind

end Talmud.FacingHomes
