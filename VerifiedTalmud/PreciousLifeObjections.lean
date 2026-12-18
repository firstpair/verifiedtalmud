import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4b:8-9. Rava challenges the arrogance reading on both the adjective and the direction of the hunt.
MODEL: Represent a proposed repair by fitting the pride description and matching the proposed subject and object. These are Rava’s linguistic objections, not a judgment about actual conduct.
-/
namespace Talmud.PreciousLifeObjections
open Catalog

def test (v : Person) (a d : Prop) := v=«rava» ∧ (a ∧ d)

def attribution8 : List String := ["ומאי", "(משלי", "ו,", "כו)", "ואשת", "איש", "נפש", "יקרה", "תצוד", "אמר", "רבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "אדם", "שיש", "בו", "גסות", "הרוח", "לבסוף", "נכשל", "באשת", "איש", "שנא'", "ואשת", "איש", "נפש", "יקרה", "תצוד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution8.drop 10).take 4 = ["רבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 15).take 1 = ["יוחנן"]) else
  false

theorem criterion (a d : Prop) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬test «rava» a d ∧ test «rava» True d ↔ ¬a ∧ d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a d : Prop) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬test «rava» True d ∧ ¬test «rava» a True ↔ ¬a ∧ ¬d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PreciousLifeObjections
