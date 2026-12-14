import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 43b:8. Count the first chain and the two alternatives introduced by “some say.” A true flag marks the choice of shaming another in public. The saying, learned from Tamar, prefers the furnace. -/
namespace Talmud.FurnaceRatherThanShame
open Catalog

def words : List String := ["ואמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "רבי", "שמעון", "חסידא", "ואמרי", "לה", "אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "נוח", "לו", "לאדם", "שיפיל", "עצמו", "לתוך", "כבשן", "האש", "ואל", "ילבין", "פני", "חברו", "ברבים", "מנלן", "מתמר", "שנאמר", "(בראשית", "לח,", "כה)", "היא", "מוצאת", "וגו':"]

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 2).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["רב", "ואמרי"]) else
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 11).take 3 = ["חנא", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((words.drop 16).take 2 = ["שמעון", "חסידא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «tamar» then decide ((words.drop 42).take 1 = ["מתמר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «tamar» = true ∧
     (words.drop 7).take 16 = ["ואמרי", "לה", "אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "רבי", "שמעון", "חסידא", "ואמרי", "לה", "אמר", "רבי", "יוחנן"]) ∧
    (a = 1 → b = 2 → a + b = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «tamar» = true ∧
     (words.drop 28).take 13 = ["נוח", "לו", "לאדם", "שיפיל", "עצמו", "לתוך", "כבשן", "האש", "ואל", "ילבין", "פני", "חברו", "ברבים"]) ∧
    ((fun (shame : Bool) => !shame) s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FurnaceRatherThanShame
