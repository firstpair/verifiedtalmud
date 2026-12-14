import VerifiedTalmud.Catalog
/-! 31b:15. The first flag marks speakers who are students, the second that the one addressed is their teacher; it is not proper for students to speak so to their teacher. Rav Naḥman bar Yitzḥak notes that Rabban Yoḥanan ben Zakkai was Rabbi Eliezer’s teacher, not his colleague; the rule forbids only students addressing their own teacher. -/
namespace Talmud.StudentsNotSayingYourTeacher
open Catalog

def words : List String := ["רב", "נחמן", "בר", "יצחק", "מאי", "טעמא", "לא", "אמר", "כרב", "פפא", "אמר", "לך", "אי", "סלקא", "דעתך", "רבן", "יוחנן", "בן", "זכאי", "חבריו", "דרבי", "אליעזר", "מי", "הוה", "רבו", "הוה", "ואידך", "כיון", "דתלמידים", "הוו", "לאו", "אורח", "ארעא", "למימרא", "ליה", "לרביה", "רבך"]

abbrev properToSay (speakersAreStudents addresseeIsTheirTeacher : Bool) : Bool := !(speakersAreStudents && addresseeIsTheirTeacher)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-pappa» then decide ((words.drop 8).take 2 = ["כרב", "פפא"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 16).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 6 = ["כיון", "דתלמידים", "הוו", "לאו", "אורח", "ארעא"]) ∧
    (properToSay true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s t : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 2 = ["רבו", "הוה"]) ∧
    (properToSay s t = false ↔ (s = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.StudentsNotSayingYourTeacher
