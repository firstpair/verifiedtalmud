import VerifiedTalmud.Catalog

namespace Talmud.BeamOrPostBoundary
open Catalog

/- SOURCE: Eruvin 8b:13–15.
MODELING: Represent two rival explanations of the beam by the same geometric choice. Under either an exterior boundary includes the strip. Hisda excludes use between posts. -/

def boundary (usesBeam : Prop) (outsideEdge : Prop) (allowStrip : Prop) := usesBeam → (allowStrip ↔ outsideEdge)

def post (p : Person) (usesBeam : Prop) (allowStrip : Prop) := p=«rav-chisda» ∧ (¬usesBeam → ¬allowStrip)

theorem commonCalculation (usesBeam : Prop) (outsideEdge : Prop) (allowStrip : Prop) : boundary usesBeam outsideEdge allowStrip ∧ post «rav-chisda» usesBeam allowStrip ↔ (allowStrip ↔ usesBeam ∧ outsideEdge) := by
  unfold boundary post at *
  grind

theorem locationOfDisagreement (usesBeam : Prop) (allowStrip : Prop) : post «rav-chisda» usesBeam allowStrip → (¬(boundary usesBeam True allowStrip ↔ boundary usesBeam False allowStrip) ↔ usesBeam) := by
  unfold boundary post at *
  grind

end Talmud.BeamOrPostBoundary
