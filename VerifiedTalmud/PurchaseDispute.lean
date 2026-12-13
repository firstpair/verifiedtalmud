import VerifiedTalmud.Catalog

namespace Talmud.PurchaseDispute
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 3:5:3.
MODELING: Compare Zeira's restriction to the producer's own floor with Abbahu’s inclusion of the purchase case. Take the closing report to couple the two subjects of dispute. -/

def zeira (p : Person) (purchase : Prop) (disputed : Prop) := p=«rav-zera» ∧ (purchase → ¬disputed)

def abahu (p : Person) (purchase : Prop) (disputed : Prop) := p=«rabbi-abahu» ∧ (purchase → disputed)

def linked (disputed : Prop) (mixture : Prop) (fifth : Prop) := (mixture ↔ disputed) ∧ (fifth ↔ disputed)

theorem separatingCase (purchase : Prop) (disputed : Prop) : purchase → ¬(zeira «rav-zera» purchase disputed ∧ abahu «rabbi-abahu» purchase disputed) := by
  unfold zeira abahu at *
  grind

theorem effectOnBothQuestions (purchase : Prop) (disputed : Prop) (mixture : Prop) (fifth : Prop) : purchase → linked disputed mixture fifth → (abahu «rabbi-abahu» purchase disputed ↔ mixture) ∧ (zeira «rav-zera» purchase disputed ↔ ¬fifth) := by
  unfold zeira abahu linked at *
  grind

end Talmud.PurchaseDispute
