import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59a:3. The flags mark entering the furnace and shaming another in public. The Talmud names Tamar and cites the verse about her message to her father-in-law. The saying is transmitted by Mar Zutra bar Tuviya in the name of Rav, with alternative chains. -/
namespace Talmud.PublicShamingFurnace
open Catalog

def words : List String := ["(ואמר)", "מר", "זוטרא", "בר", "טוביה", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "ר\"ש", "חסידא", "ואמרי", "לה", "א\"ר", "יוחנן", "משום", "רשב\"י", "נוח", "לו", "לאדם", "שיפיל", "עצמו", "לכבשן", "האש", "ואל", "ילבין", "פני", "חבירו", "ברבים", "מנ\"ל", "מתמר", "דכתיב", "(בראשית", "לח,", "כה)", "היא", "מוצאת", "והיא", "שלחה", "אל", "חמיה"]

abbrev proof (p : Person) : Bool := decide (p = «tamar»)
abbrev chosen (furnace shame : Bool) := furnace && !shame

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 2).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 11).take 3 = ["חנא", "בר", "ביזנא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  if p = «tamar» then decide ((words.drop 36).take 1 = ["מתמר"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «tamar» = true ∧
     (words.drop 23).take 12 = ["נוח", "לו", "לאדם", "שיפיל", "עצמו", "לכבשן", "האש", "ואל", "ילבין", "פני", "חבירו", "ברבים"]) ∧
    (chosen f s = true ↔ f = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «tamar» = true ∧
     (words.drop 36).take 2 = ["מתמר", "דכתיב"]) ∧
    (proof «tamar» = true ∧ ∀ p : Person, proof p = true → p = «tamar») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.PublicShamingFurnace
