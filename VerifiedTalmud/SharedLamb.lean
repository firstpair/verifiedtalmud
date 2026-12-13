import VerifiedTalmud.Catalog

namespace Talmud.SharedLamb
open Catalog

/- SOURCE: Pesachim 88a:15–16.
MODELING: Naḥman reconciles the reports about a jointly owned slave through partner objections. Model mutual freedom as neither owner objecting to the choice, without assigning simultaneous membership. -/

def sharedLamb (p : Person) (first : Prop) (second : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬first ∧ ¬second)

theorem criterion (first : Prop) (second : Prop) : ¬sharedLamb «rav-nachman-b-yaakov» first second ∧ sharedLamb «rav-nachman-b-yaakov» False second ↔ first ∧ ¬second := by
  unfold sharedLamb at *
  grind

theorem consequence (first : Prop) (second : Prop) : sharedLamb «rav-nachman-b-yaakov» first second ↔ sharedLamb «rav-nachman-b-yaakov» second first := by
  unfold sharedLamb at *
  grind

end Talmud.SharedLamb
