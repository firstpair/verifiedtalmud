import VerifiedTalmud.Catalog

namespace Talmud.NisibisFootwear
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 12:1:8.
MODELING: Condition Yose’s local argument on the procedure actually occurring using one of the two kinds. Distinguish validity from Meir’s prospective objection. -/

def testimony (p : Person) (sandalAvailable : Prop) (sandal : Prop) (shoe : Prop) := p=«rabbi-yose-b-chalafta» ∧ (sandal ∨ shoe) ∧ (sandal → sandalAvailable)

def afterward (shoe : Prop) (valid : Prop) := shoe → valid

theorem localDeduction (sandalAvailable : Prop) (sandal : Prop) (shoe : Prop) (valid : Prop) : testimony «rabbi-yose-b-chalafta» sandalAvailable sandal shoe → ¬sandalAvailable → afterward shoe valid → shoe ∧ valid := by
  unfold testimony afterward at *
  grind

theorem evidenceNeeded (sandalAvailable : Prop) (sandal : Prop) (shoe : Prop) (valid : Prop) : testimony «rabbi-yose-b-chalafta» sandalAvailable sandal shoe → afterward shoe valid → ¬valid → sandalAvailable ∧ sandal ∧ ¬shoe := by
  unfold testimony afterward at *
  grind

end Talmud.NisibisFootwear
