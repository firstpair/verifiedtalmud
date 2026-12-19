import VerifiedTalmud.Catalog
/-! 23a:10–13. Petulant son. Fulfilled above. -/
namespace Talmud.ChoniLikeAPetulantSon
open Catalog

def paragraph10 : List String := ["אבל", "מה", "אעשה", "לך", "שאתה", "מתחטא", "לפני", "המקום", "ועושה", "לך", "רצונך", "כבן", "שמתחטא", "על", "אביו", "ועושה", "לו", "רצונו", "ואומר", "לו", "אבא", "הוליכני", "לרחצני", "בחמין", "שטפני", "בצונן", "תן", "לי", "אגוזים", "שקדים", "אפרסקים", "ורמונים", "ונותן", "לו", "ועליך", "הכתוב", "אומר", "(משלי", "כג,", "כה)", "ישמח", "אביך", "ואמך", "ותגל", "יולדתך"]
def paragraph11 : List String := ["תנו", "רבנן", "מה", "שלחו", "בני", "לשכת", "הגזית", "לחוני", "המעגל", "(איוב", "כב,", "כח)", "ותגזר", "אומר", "ויקם", "לך", "ועל", "דרכיך", "נגה", "אור"]
def paragraph12 : List String := ["ותגזר", "אומר", "אתה", "גזרת", "מלמטה", "והקדוש", "ברוך", "הוא", "מקיים", "מאמרך", "מלמעלה", "ועל", "דרכיך", "נגה", "אור", "דור", "שהיה", "אפל", "הארת", "בתפלתך"]
def paragraph13 : List String := ["כי", "השפילו", "ותאמר", "גוה", "דור", "שהיה", "שפל", "הגבהתו", "בתפלתך", "ושח", "עינים", "יושיע", "דור", "ששח", "בעונו", "הושעתו", "בתפלתך", "ימלט", "אי", "נקי", "דור", "שלא", "היה", "נקי", "מלטתו", "בתפלתך", "ונמלט", "בבור", "כפיך", "מלטתו", "במעשה", "ידיך", "הברורין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev fulfilled5058 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «choni-hameagel1» then decide ((words.drop 52).take 2 = ["לחוני", "המעגל"]) else
  false

theorem textualCase  :
    (inPassage «choni-hameagel1» = true ∧
     (words.drop 11).take 7 = ["כבן", "שמתחטא", "על", "אביו", "ועושה", "לו", "רצונו"]) ∧
    (fulfilled5058 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «choni-hameagel1» = true ∧
     (words.drop 67).take 9 = ["אתה", "גזרת", "מלמטה", "והקדוש", "ברוך", "הוא", "מקיים", "מאמרך", "מלמעלה"]) ∧
    (fulfilled5058 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChoniLikeAPetulantSon
