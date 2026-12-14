import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 67b:13–14. The flag records that the alternative is shaming another person in public. The saying is transmitted under three alternative chains of names. The flag records giving food that is ready to eat, as she does at home. Mar Ukva gives money, and his feet are scorched. -/
namespace Talmud.UkvaInTheOven
open Catalog

def paragraph13 : List String := ["כיון", "דחזיוה", "דקא", "מצלי", "ליה", "לדשא", "נפק", "בתרייהו", "רהוט", "מקמיה", "עיילי", "לההוא", "אתונא", "דהוה", "גרופה", "נורא", "הוה", "קא", "מיקליין", "כרעיה", "דמר", "עוקבא", "אמרה", "ליה", "דביתהו", "שקול", "כרעיך", "אותיב", "אכרעאי", "חלש", "דעתיה", "אמרה", "ליה", "אנא", "שכיחנא", "בגויה", "דביתא", "ומקרבא", "אהנייתי"]
def paragraph14 : List String := ["ומאי", "כולי", "האי", "דאמר", "מר", "זוטרא", "בר", "טוביה", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "הונא", "בר", "ביזנא", "אמר", "ר\"ש", "חסידא", "ואמרי", "לה", "א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "נוח", "לו", "לאדם", "שימסור", "עצמו", "לתוך", "כבשן", "האש", "ואל", "ילבין", "פני", "חברו", "ברבים", "מנא", "לן", "מתמר", "דכתיב", "(בראשית", "לח,", "כה)", "היא", "מוצאת"]

def words : List String := paragraph13 ++ paragraph14
abbrev preferFurnace (wouldShame : Bool) := wouldShame
abbrev feetBurn (givesReadyFood : Bool) := !givesReadyFood

def inPassage (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((words.drop 20).take 2 = ["דמר", "עוקבא"]) else
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 44).take 3 = ["זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 47).take 3 = ["אמר", "רב", "ואמרי"]) else
  if p = «rav-huna-b-bizna» then decide ((words.drop 53).take 3 = ["הונא", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((words.drop 58).take 1 = ["חסידא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 62).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 65).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 68).take 13 = ["נוח", "לו", "לאדם", "שימסור", "עצמו", "לתוך", "כבשן", "האש", "ואל", "ילבין", "פני", "חברו", "ברבים"]) ∧
    (preferFurnace s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «mar-ukva» = true ∧
     inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-huna-b-bizna» = true ∧
     inPassage «rabbi-shimon-hasida» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 6 = ["הוה", "קא", "מיקליין", "כרעיה", "דמר", "עוקבא"] ∧
     (words.drop 33).take 6 = ["אנא", "שכיחנא", "בגויה", "דביתא", "ומקרבא", "אהנייתי"]) ∧
    (feetBurn g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.UkvaInTheOven
