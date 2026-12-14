import VerifiedTalmud.Catalog
/-! 4a:6–7. The first flag takes the word to mean a dog. The verse says the shegal drank wine. A dog taught to drink wine satisfies the verse. -/
namespace Talmud.ShegalAndTheWine
open Catalog

def paragraph6 : List String := ["(אמר)", "רב", "יוסף", "ואיתימא", "רבי", "יצחק", "מנלן", "דאחמיץ", "מהכא", "(נחמיה", "ב,", "ו)", "ויאמר", "לי", "המלך", "והשגל", "יושבת", "אצלו", "מאי", "שגל", "אמר", "רבה", "בר", "לימא", "משמיה", "דרב", "כלבתא"]
def paragraph7 : List String := ["אלא", "מעתה", "הא", "דכתיב", "(דניאל", "ה,", "כג)", "ועל", "מרא", "שמיא", "התרוממת", "ולמאנייא", "די", "ביתיה", "היתיו", "קדמך", "ואנת", "ורברבניך", "שגלתך", "ולחנתך", "חמרא", "שתין", "בהון", "ואי", "שגל", "כלבתא", "היא", "כלבתא", "בת", "משתיא", "חמרא", "היא", "הא", "לא", "קשיא", "דמלפא", "לה", "ושתייא"]

def words : List String := paragraph6 ++ paragraph7
abbrev consistent (meansDog trainedToDrink : Bool) := !meansDog || trainedToDrink

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav» then decide ((words.drop 24).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 3 = ["משמיה", "דרב", "כלבתא"]) ∧
    (consistent d t = false ↔ d = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 62).take 3 = ["דמלפא", "לה", "ושתייא"]) ∧
    (consistent d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShegalAndTheWine
