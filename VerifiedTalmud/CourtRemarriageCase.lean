import VerifiedTalmud.Catalog

namespace Talmud.CourtRemarriageCase
open Catalog

/- SOURCE: Yevamot 92a:8–10.
MODELING: Yohanan limits this reading to the prohibited unions mentioned. Compare it with the broader interpretation in paragraph nine. These are the only two grounds tested. -/

def difference (p : Person) (listed : Prop) (nonmarital : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((nonmarital ∨ listed) ∧ ¬listed)

theorem criterion (listed : Prop) (nonmarital : Prop) : difference «rabbi-yochanan-b-napacha» listed nonmarital ↔ nonmarital ∧ ¬listed := by
  unfold difference at *
  grind

theorem consequence (listed : Prop) (nonmarital : Prop) (h : listed ↔ ¬nonmarital) : ¬difference «rabbi-yochanan-b-napacha» listed nonmarital ↔ listed := by
  unfold difference at *
  grind

end Talmud.CourtRemarriageCase
