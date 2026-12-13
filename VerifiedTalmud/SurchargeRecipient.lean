import VerifiedTalmud.Catalog

namespace Talmud.SurchargeRecipient
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:3:5.
MODELING: For the priestly grandfather case, count receipts of the tribe alone. Hold the fifth symbolic. Mana’s proposal credits the fifth even under Lakish, while the Aha report extends disagreement. -/

def tribe (p : Person) (concede : Bool) (base extra : Nat) := if p=«rabbi-yochanan-b-napacha» then base+extra else if concede then extra else 0

theorem principal (n e : Nat) : tribe «rabbi-yochanan-b-napacha» true n e - tribe «rabbi-shimon-b-lakish» true n e=n := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [tribe,h]

theorem gap (n e : Nat) : tribe «rabbi-shimon-b-lakish» true n e ≠ tribe «rabbi-shimon-b-lakish» false n e ↔ 0<e := by
  have h : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [tribe,h]; omega

end Talmud.SurchargeRecipient
