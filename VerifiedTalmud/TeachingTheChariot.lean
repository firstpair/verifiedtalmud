import VerifiedTalmud.Catalog
/-! 13a:8–10. He answered that such matters stay under the tongue. Rabbi Yitzḥak of the baraita is not linked. -/
namespace Talmud.TeachingTheChariot
open Catalog

def paragraph8 : List String := ["רב", "יוסף", "הוה", "גמיר", "מעשה", "המרכבה", "סבי", "דפומבדיתא", "הוו", "תנו", "במעשה", "בראשית", "אמרו", "ליה", "ליגמור", "לן", "מר", "מעשה", "מרכבה", "אמר", "להו", "אגמרון", "לי", "מעשה", "בראשית", "בתר", "דאגמרון", "אמרו", "ליה", "ליגמרון", "מר", "במעשה", "מרכבה", "אמר", "להו", "תנינא", "בהו", "(שיר", "השירים", "ד,", "יא)", "דבש", "וחלב", "תחת", "לשונך", "דברים", "המתוקין", "מדבש", "וחלב", "יהו", "תחת", "לשונך"]
def paragraph9 : List String := ["ר'", "אבהו", "אמר", "מהכא", "(משלי", "כז,", "כו)", "כבשים", "ללבושך", "דברים", "שהן", "כבשונו", "של", "עולם", "יהיו", "תחת", "לבושך", "אמרו", "ליה", "תנינן", "בהו", "עד", "(יחזקאל", "ב,", "א)", "ויאמר", "אלי", "בן", "אדם", "אמר", "להו", "הן", "הן", "מעשה", "המרכבה"]
def paragraph10 : List String := ["מיתיבי", "עד", "היכן", "מעשה", "המרכבה", "רבי", "אומר", "עד", "(יחזקאל", "א,", "כז)", "וארא", "בתרא", "ר'", "יצחק", "אומר", "עד", "החשמל", "עד", "וארא", "מגמרינן", "מכאן", "ואילך", "מסרינן", "ראשי", "פרקים", "איכא", "דאמרי", "עד", "וארא", "מסרינן", "ראשי", "פרקים", "מכאן", "ואילך", "אם", "הוא", "חכם", "מבין", "מדעתו", "אין", "אי", "לא", "לא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev revealed (askedAfterTeaching keptUnderTongue : Bool) := askedAfterTeaching && !keptUnderTongue
abbrev outlinesGiven (pastTheVerse wise : Bool) := !pastTheVerse || wise

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["רב", "יוסף", "הוה", "גמיר"]) else
  if p = «rabbi-abahu» then decide ((words.drop 53).take 3 = ["אבהו", "אמר", "מהכא"]) else
  if p = «rabi» then decide ((words.drop 92).take 3 = ["רבי", "אומר", "עד"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 45).take 7 = ["דברים", "המתוקין", "מדבש", "וחלב", "יהו", "תחת", "לשונך"]) ∧
    (revealed a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 122).take 9 = ["אם", "הוא", "חכם", "מבין", "מדעתו", "אין", "אי", "לא", "לא"]) ∧
    (outlinesGiven true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TeachingTheChariot
