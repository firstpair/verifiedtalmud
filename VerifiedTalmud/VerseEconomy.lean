import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VerseEconomy
open Catalog

/- SOURCE: Sanhedrin 61a:1–3.
MODELING: Formalize Pappa’s distinction between an independently known item prohibition and the separate rule about the person. Spare denotes a verse available for further inference. -/

def availability (p : Person) (item : Prop) (person : Prop) (spare : Prop) := p=«rav-pappa» ∧ (spare → item ∧ person)

def narrow (item : Prop) (spare : Prop) := item → spare

def attribution1 : List String := ["אסורה", "וריש", "לקיש", "אמר", "מותרת"]
def attribution3 : List String := ["מתקיף", "לה", "רב", "פפא", "ולרבי", "יוחנן", "לא", "בעי", "קרא", "עד", "כאן", "לא", "קא", "אסר", "רבי", "יוחנן", "אלא", "בהמה", "אבל", "גברא", "לא", "בר", "קטלא", "הוא", "ואתא", "קרא", "לחיובי", "גברא", "לקטלא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((attribution1.drop 1).take 2 = ["וריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem hiddenPremise (item : Prop) (person : Prop) (spare : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (availability «rav-pappa» item person spare → narrow item spare → item → person) := by
  refine ⟨by decide, ?_⟩
  unfold availability narrow at *
  grind

theorem negativeTest (item : Prop) (person : Prop) (spare : Prop) : (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (item → ¬person → availability «rav-pappa» item person spare → ¬spare ∧ ¬narrow item spare) := by
  refine ⟨by decide, ?_⟩
  unfold availability narrow at *
  grind

end Talmud.VerseEconomy
