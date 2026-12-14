import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17a:15–16. The definition records the Psalm verse each Sage cites. Both cite Psalms 113:2, Rav Avya its opening and Rav Naḥman bar Yitzḥak, or in another version Rav Aḥa bar Ya’akov, its close. -/
namespace Talmud.HallelVersesForReadingInOrder
open Catalog

def paragraph15 : List String := ["הלל", "מנלן", "רבה", "אמר", "דכתיב", "(תהלים", "קיג,", "ג)", "ממזרח", "שמש", "עד", "מבואו", "רב", "יוסף", "אמר", "(תהלים", "קיח,", "כד)", "זה", "היום", "עשה", "ה'"]
def paragraph16 : List String := ["רב", "אויא", "אמר", "(תהלים", "קיג,", "ב)", "יהי", "שם", "ה'", "מבורך", "ורב", "נחמן", "בר", "יצחק", "ואיתימא", "ר'", "אחא", "בר", "יעקב", "אמר", "מהכא", "(תהלים", "קיג,", "ב)", "מעתה", "ועד", "עולם"]

def words : List String := paragraph15 ++ paragraph16
def psalmVerse (p : Person) : String := if p = «rabbah-b-nachmani» then "113:3" else if p = «rav-yosef-b-chiyya» then "118:24" else if p = «rav-avya» then "113:2" else if p = «rav-nahman-b-yitzhak» then "113:2" else if p = «rav-aha-b-yaakov» then "113:2" else ""

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 2).take 3 = ["רבה", "אמר", "דכתיב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «rav-avya» then decide ((words.drop 22).take 3 = ["רב", "אויא", "אמר"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 32).take 4 = ["ורב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 38).take 4 = ["אחא", "בר", "יעקב", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 8).take 4 = ["ממזרח", "שמש", "עד", "מבואו"]) ∧
    (psalmVerse «rabbah-b-nachmani» = "113:3" ∧ psalmVerse «rav-yosef-b-chiyya» = "118:24") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-avya» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 46).take 3 = ["מעתה", "ועד", "עולם"]) ∧
    (psalmVerse «rav-avya» = psalmVerse «rav-nahman-b-yitzhak» ∧ psalmVerse «rav-nahman-b-yitzhak» = psalmVerse «rav-aha-b-yaakov») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HallelVersesForReadingInOrder
