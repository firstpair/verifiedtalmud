import VerifiedTalmud.Catalog

namespace Talmud.PrayerReturnPoints
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:1:9.
MODELING: Yohanan’s New Moon rule and the analogous return in this passage. The Hebrew gives Hear prayer for unmoved feet where English stops early. -/

def moon (p : Person) (moved : Prop) (start : Prop) (service : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (start ↔ moved) ∧ (service ↔ ¬moved)

def rain (moved : Prop) (start : Prop) (hear : Prop) := (start ↔ moved) ∧ (hear ↔ ¬moved)

theorem sharedTrigger (moved : Prop) (start : Prop) (service : Prop) (hear : Prop) : moon «rabbi-yochanan-b-napacha» moved start service → rain moved start hear → (service ∨ hear ↔ ¬start) := by
  unfold moon rain at *
  grind

theorem matchingBranches (moved : Prop) (start : Prop) (service : Prop) (hear : Prop) : moon «rabbi-yochanan-b-napacha» moved start service → rain moved start hear → (service ↔ hear) := by
  unfold moon rain at *
  grind

end Talmud.PrayerReturnPoints
