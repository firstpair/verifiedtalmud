import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContinuingSettlement
open Catalog
set_option autoImplicit false

def fulfillment (p : Person) (b s : Prop) := p=«rav-huna» ∧ b ∨ p=«rabbi-yochanan-b-napacha» ∧ s

def attribution17 : List String := ["רב", "הונא", "אמר", "קיים", "משום", "דרב", "אסי", "דאמר", "רב", "אסי", "אין", "בן", "דוד", "בא", "עד", "שיכלו", "כל", "נשמות", "שבגוף", "שנאמר", "(ישעיהו", "נז,", "טז)", "כי", "רוח", "מלפני", "יעטוף", "וגו'", "ורבי", "יוחנן", "אמר", "לא", "קיים", "פריה", "ורביה", "לשבת", "יצרה", "בעינן", "והא", "ליכא"]

def participant (p : Person) : Bool :=
  if p = «rav-assi» then decide ((attribution17.drop 8).take 2 = ["רב", "אסי"]) else
  if p = «king-david» then decide ((attribution17.drop 11).take 2 = ["בן", "דוד"]) else
  if p = «isaiah» then decide ((attribution17.drop 20).take 1 = ["(ישעיהו"]) else
  false

theorem point (b s : Prop) (x : s → b) : (participant «rav-assi» = true ∧
     participant «king-david» = true ∧
     participant «isaiah» = true) ∧
    (((fulfillment «rav-huna» b s ↔ fulfillment «rabbi-yochanan-b-napacha» b s) ↔ (b → s)) ∧ (fulfillment «rabbi-yochanan-b-napacha» b s → fulfillment «rav-huna» b s)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fulfillment at *
  grind

theorem loss (b : Prop) (x : b) : (participant «rav-assi» = true ∧
     participant «king-david» = true ∧
     participant «isaiah» = true) ∧
    (fulfillment «rav-huna» b False ∧ ¬ fulfillment «rabbi-yochanan-b-napacha» b False ∧ fulfillment «rabbi-yochanan-b-napacha» b True) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav-huna» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold fulfillment at *
  grind

end Talmud.ContinuingSettlement
