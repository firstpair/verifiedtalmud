import VerifiedTalmud.Catalog

namespace Talmud.CustodyJudgment
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:9:3.
MODELING: Compare the two capital custody rules, holding the other Mishnah conditions fixed. The separate report about the wife is not used. -/

def narrow (p : Person) (criminal : Prop) (sentenced : Prop) := p=«rebbi-yudan-b-rav-hama» ∧ criminal ∧ sentenced

def wide (p : Person) (criminal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ criminal

theorem disputedInterval (criminal : Prop) (sentenced : Prop) : wide «rabbi-yochanan-b-napacha» criminal ∧ ¬narrow «rebbi-yudan-b-rav-hama» criminal sentenced ↔ criminal ∧ ¬sentenced := by
  unfold narrow wide at *
  grind

theorem commonVerdict (criminal : Prop) (sentenced : Prop) : sentenced → (narrow «rebbi-yudan-b-rav-hama» criminal sentenced ↔ wide «rabbi-yochanan-b-napacha» criminal) := by
  unfold narrow wide at *
  grind

end Talmud.CustodyJudgment
