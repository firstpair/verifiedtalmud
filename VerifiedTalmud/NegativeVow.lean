import VerifiedTalmud.Catalog

namespace Talmud.NegativeVow
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 1:4:4.
MODELING: Represent the question transmitted from Yohanan about Meir as testing whether negating sacrifice status in one category forces it in the other. Use a contrast principle only as a hypothesis. -/

def question (a b : Person) (u e : Prop) := a=«rabbi-yochanan-b-napacha» ∧ b=«rabbi-meir» ∧ (¬u → e)

def ordinary (uneatenSacred : Prop) (eatenSacred : Prop) := ¬uneatenSacred ∧ ¬eatenSacred

theorem contraryExample (uneatenSacred : Prop) (eatenSacred : Prop) : ¬question «rabbi-yochanan-b-napacha» «rabbi-meir» uneatenSacred eatenSacred ↔ ordinary uneatenSacred eatenSacred := by
  unfold question ordinary at *
  grind

theorem missingPremise (uneatenSacred : Prop) (eatenSacred : Prop) : (uneatenSacred ∨ eatenSacred → question «rabbi-yochanan-b-napacha» «rabbi-meir» uneatenSacred eatenSacred) ∧ ¬question «rabbi-yochanan-b-napacha» «rabbi-meir» False False := by
  unfold question at *
  grind

end Talmud.NegativeVow
