import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContrastingDecisions
open Catalog
set_option autoImplicit false

def judgments (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a → ¬b) ∧ (¬a → b))

def attribution2 : List String := ["אמר", "רבי", "יוחנן", "חכמתא", "דרבי", "חנינא", "גרמא", "לי", "דלא", "אחזי", "דמא", "מטמינא", "מטהר", "מטהרנא", "מטמא", "אמר", "רבי", "אלעזר", "ענוותנותא", "דרבי", "חנינא", "גרמא", "לי", "דחזאי", "דמא", "ומה", "רבי", "חנינא", "דענותן", "הוא", "מחית", "נפשיה", "לספק", "וחזי", "אנא", "לא", "אחזי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution2.drop 16).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 26).take 3 = ["רבי", "חנינא", "דענותן"]) else
  false

theorem opposite (a b : Prop) (h : judgments «rabbi-yochanan-b-napacha» a b) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((b ↔ ¬a) ∧ (a ∨ b)) := by
  refine ⟨by decide, ?_⟩
  unfold judgments at *
  grind

theorem comparison (a b c d : Prop) (h : judgments «rabbi-yochanan-b-napacha» a b) (k : judgments «rabbi-yochanan-b-napacha» c d) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((a ↔ c) ↔ (b ↔ d)) := by
  refine ⟨by decide, ?_⟩
  unfold judgments at *
  grind

end Talmud.ContrastingDecisions
