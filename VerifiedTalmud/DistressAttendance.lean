import VerifiedTalmud.Catalog

namespace Talmud.DistressAttendance
open Catalog

/- SOURCE: Sukkah 26a:9.
MODELING: Rava’s explanation exempts the sick person with attendants, but exempts only the person in distress for ordinary discomfort. -/

def distressAttendance (p : Person) (sick : Prop) (distressed : Prop) (attendant : Prop) := p=rava ∧ (sick ∨ (distressed ∧ ¬attendant))

theorem criterion (sick : Prop) (distressed : Prop) : distressAttendance rava sick distressed False ∧ ¬distressAttendance rava sick distressed True ↔ distressed ∧ ¬sick := by
  unfold distressAttendance at *
  grind

theorem consequence (sick : Prop) (distressed : Prop) : distressAttendance rava sick distressed True ∧ distressAttendance rava sick distressed False ↔ sick := by
  unfold distressAttendance at *
  grind

end Talmud.DistressAttendance
