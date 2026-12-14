import VerifiedTalmud.Catalog

namespace Talmud.VisibilityQualification
open Catalog

/- SOURCE: Bekhorot 41a:22–23.
MODELING: For the nonbone case compare the blanket exclusion attributed to Rava with the Gemara's possible visibility qualification. No decision that the qualification was accepted. -/

def unqualified (p : Person) (recognized : Prop) := p=rava ∧ ¬recognized

def limited (visible : Prop) (recognized : Prop) := recognized ↔ visible

theorem whenReadingsCoincide (visible : Prop) (recognized : Prop) : (unqualified rava recognized ↔ limited visible recognized) ↔ ¬visible := by
  unfold unqualified limited at *
  grind

theorem whatRecognitionEntails (visible : Prop) (recognized : Prop) : recognized → limited visible recognized → visible ∧ ¬unqualified rava recognized := by
  unfold unqualified limited at *
  grind

end Talmud.VisibilityQualification
