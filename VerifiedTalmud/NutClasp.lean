import VerifiedTalmud.Catalog

namespace Talmud.NutClasp
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:7:1–2.
MODELING: Use Ada’s comparison to Meir just for first fastening with one of the listed objects. The walnut alone is movable. -/

def usable (p : Person) (first nut : Prop) := (p=«rabban-shimon-b-gamliel-(ii)» ∨ p=«rabbi-meir») ∧ (first → nut)

theorem loss (n : Prop) : usable «rabban-shimon-b-gamliel-(ii)» False n ∧ ¬usable «rabbi-meir» True n ↔ ¬n := by
  unfold usable at *
  grind

theorem pair (a b : Prop) : usable «rabbi-meir» a True ∧ usable «rabban-shimon-b-gamliel-(ii)» b False ↔ ¬b := by
  unfold usable at *
  grind

end Talmud.NutClasp
