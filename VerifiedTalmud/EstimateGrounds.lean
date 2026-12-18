import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EstimateGrounds
open Catalog
set_option autoImplicit false

def reply (p : Person) (z t r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (z ∨ t ∨ r)

def attribution2 : List String := ["א\"ר", "יצחק", "בר", "(רב)", "יוסף", "א\"ר", "יוחנן", "כל", "אחד", "ואחד", "בעצמו", "שיער", "והאיכא", "בן", "עזאי", "דלא", "נסיב"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-yosef» then decide ((attribution2.drop 1).take 4 = ["יצחק", "בר", "(רב)", "יוסף"]) else
  if p = «shimon-b-azzai» then decide ((attribution2.drop 13).take 2 = ["בן", "עזאי"]) else
  false

theorem alternatives (z t r : Prop) (a : reply «rabbi-yochanan-b-napacha» z t r) (b : ¬z) : (participant «rav-yitzhak-b-yosef» = true ∧
     participant «shimon-b-azzai» = true) ∧
    (t ∨ r) := by
  refine ⟨by decide, ?_⟩
  unfold reply at *
  grind

theorem isolate (z t r : Prop) (h : reply «rabbi-yochanan-b-napacha» z t r) : (participant «rav-yitzhak-b-yosef» = true ∧
     participant «shimon-b-azzai» = true) ∧
    (¬reply «rabbi-yochanan-b-napacha» False t r ↔ z ∧ ¬t ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold reply at *
  grind

end Talmud.EstimateGrounds
