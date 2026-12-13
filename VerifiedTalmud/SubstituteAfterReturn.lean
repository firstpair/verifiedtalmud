import VerifiedTalmud.Catalog

namespace Talmud.SubstituteAfterReturn
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:1:22.
MODELING: Distinguish the second priest's status after replacement ends from Rabbi Yohanan's retrospective validation. The Ben Illem story illustrates removal and is not evidence he officiated afterward. -/

def excluded (appointed : Prop) (ordinary : Prop) := ¬appointed ∧ ¬ordinary

def exPost (p : Person) (served : Prop) (valid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (served → valid)

def statusTest (appointed : Prop) (ordinary : Prop) (valid : Prop) := valid → appointed ∨ ordinary

theorem validityIsNotAppointment (appointed : Prop) (ordinary : Prop) (served : Prop) (valid : Prop) : excluded appointed ordinary → exPost «rabbi-yochanan-b-napacha» served valid → served → valid ∧ ¬statusTest appointed ordinary valid := by
  unfold excluded exPost statusTest at *
  grind

theorem compatibleNegativeCase (appointed : Prop) (ordinary : Prop) (served : Prop) (valid : Prop) : excluded appointed ordinary → (exPost «rabbi-yochanan-b-napacha» served valid ∧ statusTest appointed ordinary valid ↔ ¬served ∧ ¬valid) := by
  unfold excluded exPost statusTest at *
  grind

end Talmud.SubstituteAfterReturn
