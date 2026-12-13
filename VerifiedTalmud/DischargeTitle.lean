import VerifiedTalmud.Catalog

namespace Talmud.DischargeTitle
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:9:2.
MODELING: Yohanan distinguishes release from acquisition. Model the two possible titles as arising from acquisition and prior marriage respectively. -/

def dischargeTitle (p : Person) (acquired : Prop) (prior : Prop) (newTitle : Prop) (earlierTitle : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((newTitle ↔ acquired) ∧ (earlierTitle ↔ prior))

theorem criterion (newTitle : Prop) (earlierTitle : Prop) : dischargeTitle «rabbi-yochanan-b-napacha» False True newTitle earlierTitle ↔ ¬newTitle ∧ earlierTitle := by
  unfold dischargeTitle at *
  grind

theorem consequence (acquired : Prop) (prior : Prop) (newTitle : Prop) (earlierTitle : Prop) (h : dischargeTitle «rabbi-yochanan-b-napacha» acquired prior newTitle earlierTitle) : (newTitle ↔ earlierTitle) ↔ (acquired ↔ prior) := by
  unfold dischargeTitle at *
  grind

end Talmud.DischargeTitle
