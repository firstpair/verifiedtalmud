import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ValuationExclusion
open Catalog
set_option autoImplicit false

def required (p : Person) (m a : Prop) := (p=«rabbi-shimon-b-lakish» ∧ m) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (m ∨ ¬a))

def attribution4 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "מ\"ט", "דריש", "לקיש", "דאמר", "לרבנן", "קדשי", "בדק", "הבית", "היו", "בכלל", "העמדה", "והערכה", "קדשי", "מזבח", "לא", "היו", "בכלל", "העמדה", "והערכה", "דאמר", "קרא", "(ויקרא", "כז,", "יב)", "והעריך", "הכהן", "אותה", "בין", "טוב", "ובין", "רע"]

def participant (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((attribution4.drop 0).take 3 = ["אמר", "רב", "גידל"]) else
  if p = «rav» then decide ((attribution4.drop 3).take 3 = ["אמר", "רב", "מ\"ט"]) else
  false

theorem divide (m a : Prop) : (participant «rav-giddel» = true ∧
     participant «rav» = true) ∧
    (¬(required «rabbi-shimon-b-lakish» m a ↔ required «rabbi-yochanan-b-napacha» m a) ↔ ¬m ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold required at *
  grind

theorem history (m : Prop) : (participant «rav-giddel» = true ∧
     participant «rav» = true) ∧
    (¬(required «rabbi-yochanan-b-napacha» m False ↔ required «rabbi-yochanan-b-napacha» m True) ↔ ¬m ∧ ( required «rabbi-shimon-b-lakish» m False ↔ required «rabbi-shimon-b-lakish» m True)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold required at *
  grind

end Talmud.ValuationExclusion
