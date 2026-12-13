import VerifiedTalmud.Catalog

namespace Talmud.PalaceParable
open Catalog

/- SOURCE: Chagigah 16a:9–10.
MODELING: Yohanan and Elazar’s parable challenges unrestricted inspection of the past. Distinguish the fact of a past event from permission to recall it. -/

def proposed (past : Prop) (allowed : Prop) := past → allowed

def parable (p : Person) (past : Prop) (unwelcome : Prop) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ past ∧ unwelcome ∧ ¬allowed

theorem rejectedInference (past : Prop) (unwelcome : Prop) (allowed : Prop) : parable «rabbi-yochanan-b-napacha» past unwelcome allowed → ¬proposed past allowed := by
  unfold proposed parable at *
  grind

theorem restrictedAlternative (past : Prop) (unwelcome : Prop) (allowed : Prop) : parable «rabbi-yochanan-b-napacha» past unwelcome allowed → (past ∧ ¬unwelcome → allowed) ∧ ¬allowed := by
  unfold parable at *
  grind

end Talmud.PalaceParable
