import VerifiedTalmud.Catalog
/-! 6b:14. Rabbi Ḥiyya’s response to Rabbi Zeira uses the shorter reading for gleanings, forgotten sheaves and the corner, the extra mem for excluding an heir. Verify the one-letter difference without vowel points. Assume a delay otherwise within scope. The shorter form adds field gifts to ordinary obligations. The prefix independently removes the heir under the cited teaching. -/
namespace Talmud.TwoReadingsOfMeimakh
open Catalog

def words : List String := ["והאי", "מעמך", "מיבעי", "ליה", "זה", "לקט", "שכחה", "ופאה", "קרי", "ביה", "עמך", "וקרי", "ביה", "מעמך"]

def context6bp12 : List String := ["בעי", "ר'", "זירא", "יורש", "מהו", "בבל", "תאחר", "(דברים", "כג,", "כב)", "כי", "תדור", "נדר", "אמר", "רחמנא", "והא", "לא", "נדר", "או", "דלמא", "(דברים", "יב,", "ה)", "ובאת", "שמה", "והבאתם", "שמה", "והא", "מיחייב"]
def context6bp13 : List String := ["ת\"ש", "דתני", "רבי", "חייא", "(דברים", "כג,", "כב)", "מעמך", "פרט", "ליורש"]
def delayed (fieldGift heir includesGift exemptsHeir : Bool) :=
  (!fieldGift || includesGift) && !(heir && exemptsHeir)
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context6bp12.drop 1).take 2 = ["ר'", "זירא"]) else
  if p = «rabbi-chiyya» then decide ((context6bp13.drop 2).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 7 = ["מעמך", "מיבעי", "ליה", "זה", "לקט", "שכחה", "ופאה"] ∧
     (words.drop 8).take 6 = ["קרי", "ביה", "עמך", "וקרי", "ביה", "מעמך"]) ∧
    (((context6bp13.drop 7).take 3 = ["מעמך", "פרט", "ליורש"]) ∧ ("מעמך".toList = 'מ' :: "עמך".toList ∧ "מעמך".toList.drop 1 = "עמך".toList)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (gift heir : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 6 = ["קרי", "ביה", "עמך", "וקרי", "ביה", "מעמך"]) ∧
    (((context6bp13.drop 7).take 3 = ["מעמך", "פרט", "ליורש"]) ∧ (delayed gift heir true true = true ↔ heir = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases gift <;> cases heir <;> decide

end Talmud.TwoReadingsOfMeimakh
