import VerifiedTalmud.Catalog

namespace Talmud.SunDrying
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 22:4:1.
MODELING: A traveler may continue in wet garments. Model the separate sun-drying permission in the outer courtyard away from public view. -/

def sunDrying (courtyard : Prop) (sunny : Prop) (publicView : Prop) := courtyard ∧ sunny ∧ ¬publicView

theorem criterion (courtyard : Prop) (sunny : Prop) : sunDrying courtyard sunny False ∧ ¬sunDrying courtyard sunny True ↔ courtyard ∧ sunny := by
  unfold sunDrying at *
  grind

theorem consequence (sunny : Prop) (publicView : Prop) : sunDrying True sunny publicView ∧ ¬sunDrying False sunny publicView ↔ sunny ∧ ¬publicView := by
  unfold sunDrying at *
  grind

end Talmud.SunDrying
