import VerifiedTalmud.Catalog
/-! 97a:6–7. The identical numeral and noun occur after the birth and death verbs. Rava introduces the story. The narrator within it has variant names. The reply to the neighbor lies between them. The townspeople’s visit follows the second mention. This establishes narrative order only. -/
namespace Talmud.RavaKushtaSons
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "מריש", "הוה", "אמינא", "ליכא", "קושטא", "בעלמא", "אמר", "לי", "ההוא", "מרבנן", "ורב", "טבות", "שמיה", "ואמרי", "לה", "רב", "טביומי", "שמיה", "דאי", "הוו", "יהבי", "ליה", "כל", "חללי", "דעלמא", "לא", "הוה", "משני", "בדבוריה", "זימנא", "חדא", "איקלעי", "לההוא", "אתרא", "וקושטא", "שמיה", "ולא", "הוו", "משני", "בדיבורייהו", "ולא", "הוה", "מיית", "איניש", "מהתם", "בלא", "זימניה", "נסיבי", "איתתא", "מינהון", "והוו", "לי", "תרתין", "בנין", "מינה"]
def paragraph7 : List String := ["יומא", "חד", "הוה", "יתבא", "דביתהו", "וקא", "חייפא", "רישה", "אתאי", "שיבבתה", "טרפא", "אדשא", "סבר", "לאו", "אורח", "ארעא", "אמר", "לה", "ליתא", "הכא", "שכיבו", "ליה", "תרתין", "בנין", "אתו", "אינשי", "דאתרא", "לקמיה", "אמרו", "ליה", "מאי", "האי", "אמר", "להו", "הכי", "הוה", "מעשה", "א\"ל", "במטותא", "מינך", "פוק", "מאתרין", "ולא", "תגרי", "בהו", "מותנא", "בהנך", "אינשי"]

def words : List String := paragraph6 ++ paragraph7
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 54).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["אמר", "רבא"] ∧
     (words.drop 52).take 4 = ["והוו", "לי", "תרתין", "בנין"] ∧
     (words.drop 77).take 4 = ["שכיבו", "ליה", "תרתין", "בנין"]) ∧
    (hits = [54, 79]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 75).take 2 = ["ליתא", "הכא"] ∧
     (words.drop 81).take 4 = ["אתו", "אינשי", "דאתרא", "לקמיה"]) ∧
    (hits.headD 0 < 75 ∧ 75 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 81) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaKushtaSons
