import VerifiedTalmud.Catalog
/-! 54a:1–2. The three-word introduction occurs twice. This does not identify the two pupils with one another. The loss of learning follows quiet study before the second introduction. The plea about service follows the second introduction. -/
namespace Talmud.EliezerStudentReports
open Catalog

def paragraph1 : List String := ["בטשה", "ביה", "אמרה", "ליה", "לא", "כך", "כתוב", "(שמואל", "ב", "כג,", "ה)", "ערוכה", "בכל", "ושמורה", "אם", "ערוכה", "ברמ\"ח", "אברים", "שלך", "משתמרת", "ואם", "לאו", "אינה", "משתמרת", "תנא", "תלמיד", "אחד", "היה", "לרבי", "אליעזר", "שהיה", "שונה", "בלחש", "לאחר", "ג'", "שנים", "שכח", "תלמודו"]
def paragraph2 : List String := ["תנא", "תלמיד", "אחד", "היה", "לו", "לרבי", "אליעזר", "שנתחייב", "בשריפה", "למקום", "אמרו", "הניחו", "לו", "אדם", "גדול", "שמש"]

def words : List String := paragraph1 ++ paragraph2
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 25).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 5 = ["תלמיד", "אחד", "היה", "לרבי", "אליעזר"] ∧
     (words.drop 39).take 6 = ["תלמיד", "אחד", "היה", "לו", "לרבי", "אליעזר"]) ∧
    (hits = [25, 39]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 1 = ["בלחש"] ∧
     (words.drop 36).take 2 = ["שכח", "תלמודו"] ∧
     (words.drop 45).take 2 = ["שנתחייב", "בשריפה"] ∧
     (words.drop 51).take 3 = ["אדם", "גדול", "שמש"]) ∧
    (hits.headD 0 < 32 ∧ 32 < 36 ∧ 36 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 51) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerStudentReports
