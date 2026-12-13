import VerifiedTalmud.Catalog

namespace Talmud.FacialRecognition
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:2:5.
MODELING: Read the conventional birth criterion disjunctively as in the translation of ראשו ורובו. Compare Johanan and Lakish in this specific disputed case. -/

def ordinary (p : Person) (head : Prop) (majority : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (head ∨ majority)

def special (p : Person) (recognizable : Prop) := p=«rabbi-shimon-b-lakish» ∧ recognizable

theorem earlierRecognition (head : Prop) (majority : Prop) (recognizable : Prop) : special «rabbi-shimon-b-lakish» recognizable ∧ ¬ordinary «rabbi-yochanan-b-napacha» head majority ↔ recognizable ∧ ¬head ∧ ¬majority := by
  unfold ordinary special at *
  grind

theorem majorityDistinction (head : Prop) (majority : Prop) (recognizable : Prop) : (head → recognizable) → (ordinary «rabbi-yochanan-b-napacha» head majority ∧ ¬special «rabbi-shimon-b-lakish» recognizable ↔ majority ∧ ¬head ∧ ¬recognizable) := by
  unfold ordinary special at *
  grind

end Talmud.FacialRecognition
