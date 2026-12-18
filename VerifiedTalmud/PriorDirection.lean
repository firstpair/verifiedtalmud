import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriorDirection
open Catalog
set_option autoImplicit false

def resolved (p : Person) (e w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬(e ↔ w)

def attribution3 : List String := ["דתני", "איו", "רבי", "יהודה", "אומר", "אין", "אדם", "מתנה", "על", "שני", "דברים", "כאחד", "אלא", "אם", "בא", "חכם", "למזרח", "עירובו", "למזרח", "למערב", "עירובו", "למערב", "ואילו", "לכאן", "ולכאן", "לא"]
def attribution5 : List String := ["ואמר", "רבי", "יוחנן", "וכבר", "בא", "חכם"]

def participant (p : Person) : Bool :=
  if p = «ayo-eruv» then decide ((attribution3.drop 0).take 2 = ["דתני", "איו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem direction (e w : Prop) (h : resolved «rabbi-yehudah-b-ilai» e w) : (participant «ayo-eruv» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((e ↔ ¬w) ∧ (e ∨ w)) := by
  refine ⟨by decide, ?_⟩
  unfold resolved at *
  grind

theorem merge (e w : Prop) (h : resolved «rabbi-yehudah-b-ilai» e w) : (participant «ayo-eruv» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬resolved «rabbi-yehudah-b-ilai» (e ∨ w) (w ∨ e) ∧ resolved «rabbi-yehudah-b-ilai» w e) := by
  refine ⟨by decide, ?_⟩
  unfold resolved at *
  grind

end Talmud.PriorDirection
