import VerifiedTalmud.Catalog

namespace Talmud.NarrowAlleyReports
open Catalog

/- SOURCE: Eruvin 12a:5.
MODELING: Compare the two reported readings of the schools' agreement, taking the student's account as requiring at least one device. Retain the strict width cutoff and leave other widths unclassified. -/

def noDevice (p : Person) (width : Nat) (unitSize : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ width<4*unitSize

def oneDevice (width : Nat) (unitSize : Nat) (post : Prop) (beam : Prop) := width<4*unitSize ∧ (post ∨ beam)

theorem unmarkedAlley (width : Nat) (unitSize : Nat) (post : Prop) (beam : Prop) : noDevice «rabban-shimon-b-gamliel-(ii)» width unitSize ∧ ¬oneDevice width unitSize post beam ↔ width<4*unitSize ∧ ¬post ∧ ¬beam := by
  unfold noDevice oneDevice at *
  grind

theorem finalNarrowWidth (width : Nat) (unitSize : Nat) (post : Prop) (beam : Prop) : noDevice «rabban-shimon-b-gamliel-(ii)» width unitSize → ¬oneDevice width unitSize post beam → ¬noDevice «rabban-shimon-b-gamliel-(ii)» (width+1) unitSize → width+1=4*unitSize ∧ ¬post ∧ ¬beam := by
  unfold noDevice oneDevice at *
  grind

end Talmud.NarrowAlleyReports
