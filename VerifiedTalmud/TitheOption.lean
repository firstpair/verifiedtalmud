import VerifiedTalmud.Catalog

namespace Talmud.TitheOption
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:4:1–2.
MODELING: Jacob’s tithe premise concerns funding eligibility. Keep the scheduling requirements separate. -/

def compatible (p : Person) (required tithe : Prop) := p=«rabbi-yaakov-b-acha» ∧ (required → ¬tithe)

theorem optional (r : Prop) (h : compatible «rabbi-yaakov-b-acha» r True) : ¬r := by
  unfold compatible at *
  grind

theorem independent : compatible «rabbi-yaakov-b-acha» True False ∧ compatible «rabbi-yaakov-b-acha» False False := by
  unfold compatible at *
  grind

end Talmud.TitheOption
