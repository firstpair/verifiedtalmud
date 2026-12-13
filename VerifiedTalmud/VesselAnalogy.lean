import VerifiedTalmud.Catalog

namespace Talmud.VesselAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:8.
MODELING: Model the suggested transfer from sufficient cleansing for teruma to the other case, conditional on comparable severity and absence of the voluntary acceptance qualification. -/

def transfer (three : Prop) (other : Prop) (ranking : Prop) (voluntary : Prop) := three ∧ ranking ∧ ¬voluntary → other

theorem failureOfTransfer (three : Prop) (other : Prop) (ranking : Prop) (voluntary : Prop) : three → ranking → ¬other → (transfer three other ranking voluntary ↔ voluntary) := by
  unfold transfer at *
  grind

theorem rankObjection (three : Prop) (other : Prop) (ranking : Prop) (voluntary : Prop) : three → ¬other → ¬voluntary → transfer three other ranking voluntary → ¬ranking := by
  unfold transfer at *
  grind

end Talmud.VesselAnalogy
