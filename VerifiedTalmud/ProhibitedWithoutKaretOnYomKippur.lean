import VerifiedTalmud.Catalog
/-! 74a:5–6. Kinds 0, 1 and 2 are eating, drinking and labor; 3 to 6 are washing, anointing, wearing shoes and marital relations. The flag says a full measure was consumed or done. Only the first three carry karet, and only at a full measure. Rabba and Rav Yosef teach that they are derived from “a Sabbath of rest”; they are prohibited, but without karet. -/
namespace Talmud.ProhibitedWithoutKaretOnYomKippur
open Catalog

def paragraph5 : List String := ["וכל", "היכא", "דתני", "ענוש", "כרת", "לא", "תני", "אסור", "והתניא", "אע\"פ", "שאמרו", "אסור", "בכולן", "לא", "אמרו", "ענוש", "כרת", "אלא", "על", "האוכל", "ושותה", "ועושה", "מלאכה", "בלבד", "הכי", "קאמר", "כשאמרו", "אסור", "לא", "אמרו", "אלא", "בכחצי", "שיעור", "אבל", "כשיעור", "ענוש", "כרת", "ואף", "על", "פי", "שענוש", "כרת", "אין", "ענוש", "כרת", "אלא", "אוכל", "ושותה", "ועושה", "מלאכה", "בלבד"]
def paragraph6 : List String := ["ואב\"א", "כי", "קתני", "אסור", "אשארא", "דתנו", "רבה", "ורב", "יוסף", "בשאר", "סיפרי", "דבי", "רב", "מניין", "ליוה\"כ", "שאסור", "ברחיצה", "בסיכה", "ובנעילת", "הסנדל", "ובתשמיש", "המטה", "ת\"ל", "(ויקרא", "טז,", "לא)", "שבתון", "שבות"]

def words : List String := paragraph5 ++ paragraph6
abbrev karet (afflictionKind : Nat) (fullMeasure : Bool) : Bool := decide (afflictionKind ≤ 2) && fullMeasure

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 56).take 3 = ["דתנו", "רבה", "ורב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 58).take 3 = ["ורב", "יוסף", "בשאר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 13).take 11 = ["לא", "אמרו", "ענוש", "כרת", "אלא", "על", "האוכל", "ושותה", "ועושה", "מלאכה", "בלבד"]) ∧
    (karet 0 true = true ∧ karet 2 true = true ∧ karet 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 65).take 8 = ["ליוה\"כ", "שאסור", "ברחיצה", "בסיכה", "ובנעילת", "הסנדל", "ובתשמיש", "המטה"]) ∧
    (karet 3 true = false ∧ karet 6 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitedWithoutKaretOnYomKippur
