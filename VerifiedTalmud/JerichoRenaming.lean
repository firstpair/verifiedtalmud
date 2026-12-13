import VerifiedTalmud.Catalog

namespace Talmud.JerichoRenaming
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:8:4.
MODELING: Test the two evasions of the Jericho restriction described by Joshua ben Korha and Yose. Include the base case of rebuilding with the name unchanged. -/

def blocked (p : Person) (site : Prop) (nameUsed : Prop) := p=«rabbi-yehoshua-b-korha» ∧ (site ∨ nameUsed)

def literal (site : Prop) (nameUsed : Prop) := site ∧ nameUsed

theorem rejectedEvasions (site : Prop) (nameUsed : Prop) : blocked «rabbi-yehoshua-b-korha» site nameUsed ∧ ¬literal site nameUsed ↔ ¬(site ↔ nameUsed) := by
  unfold blocked literal at *
  grind

theorem movingTheLocation (site : Prop) (nameUsed : Prop) : blocked «rabbi-yehoshua-b-korha» site nameUsed → (¬blocked «rabbi-yehoshua-b-korha» False nameUsed ↔ ¬nameUsed) := by
  unfold blocked at *
  grind

end Talmud.JerichoRenaming
