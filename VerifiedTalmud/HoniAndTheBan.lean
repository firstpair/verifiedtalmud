import VerifiedTalmud.Catalog
/-! 23a:8–9. The flags mark an excess of good and an excess of punishment. He adds that in years like those of Elijah, who held the keys of rain, the Name would have been profaned. -/
namespace Talmud.HoniAndTheBan
open Catalog

def paragraph8 : List String := ["אעפ\"כ", "הביאו", "לי", "פר", "הודאה", "הביאו", "לו", "פר", "הודאה", "סמך", "שתי", "ידיו", "עליו", "ואמר", "לפניו", "רבש\"ע", "עמך", "ישראל", "שהוצאת", "ממצרים", "אינן", "יכולין", "לא", "ברוב", "טובה", "ולא", "ברוב", "פורענות", "כעסת", "עליהם", "אינן", "יכולין", "לעמוד", "השפעת", "עליהם", "טובה", "אינן", "יכולין", "לעמוד", "יהי", "רצון", "מלפניך", "שיפסקו", "הגשמים", "ויהא", "ריוח", "בעולם", "מיד", "נשבה", "הרוח", "ונתפזרו", "העבים", "וזרחה", "החמה", "ויצאו", "העם", "לשדה", "והביאו", "להם", "כמהין", "ופטריות"]
def paragraph9 : List String := ["שלח", "לו", "שמעון", "בן", "שטח", "אלמלא", "חוני", "אתה", "גוזרני", "עליך", "נידוי", "שאילו", "שנים", "כשני", "אליהו", "שמפתחות", "גשמים", "בידו", "של", "אליהו", "לא", "נמצא", "שם", "שמים", "מתחלל", "על", "ידך"]

def words : List String := paragraph8 ++ paragraph9
abbrev canBear (excessGood excessPunishment : Bool) := !excessGood && !excessPunishment
abbrev banDecreed (isHoni : Bool) := !isHoni

def inPassage (p : Person) : Bool :=
  if p = «choni-hameagel1» then decide ((words.drop 67).take 1 = ["חוני"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 63).take 3 = ["שמעון", "בן", "שטח"]) else
  if p = «elijah» then decide ((words.drop 75).take 1 = ["אליהו"]) else
  false

theorem textualCase (g p : Bool) :
    (inPassage «choni-hameagel1» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 20).take 8 = ["אינן", "יכולין", "לא", "ברוב", "טובה", "ולא", "ברוב", "פורענות"]) ∧
    (canBear g p = true ↔ g = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «choni-hameagel1» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 66).take 6 = ["אלמלא", "חוני", "אתה", "גוזרני", "עליך", "נידוי"]) ∧
    (banDecreed h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HoniAndTheBan
