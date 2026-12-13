import VerifiedTalmud.Catalog

namespace Talmud.LineageSwitch
open Catalog

/- SOURCE: Kiddushin 67b:3.
MODELING: Yohanan contrasts the paternal criterion with the more restrictive of two after conversion. Use binary restrictions for a fixed question to which both criteria apply. -/

def lineageSwitch (p : Person) (converted : Prop) (father : Prop) (mother : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (father ∨ (converted ∧ mother))

theorem criterion (father : Prop) (mother : Prop) : lineageSwitch «rabbi-yochanan-b-napacha» True father mother ∧ ¬lineageSwitch «rabbi-yochanan-b-napacha» False father mother ↔ mother ∧ ¬father := by
  unfold lineageSwitch at *
  grind

theorem consequence (father : Prop) (mother : Prop) (h : lineageSwitch «rabbi-yochanan-b-napacha» False father mother) : lineageSwitch «rabbi-yochanan-b-napacha» True father mother := by
  unfold lineageSwitch at *
  grind

end Talmud.LineageSwitch
