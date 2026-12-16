import VerifiedTalmud.Catalog
/-! 14a:10. The parallel clauses associate bread with masters of Talmud and water with masters of aggada. The explanation of aggada describes drawing the heart like water. The next title begins a distinct interpretation concerning received teachings. -/
namespace Talmud.BreadWaterAndTheTwoKindsOfLearning
open Catalog

def words : List String := ["כל", "משען", "לחם", "אלו", "בעלי", "תלמוד", "שנאמר", "(משלי", "ט,", "ה)", "לכו", "לחמו", "בלחמי", "ושתו", "ביין", "מסכתי", "וכל", "משען", "מים", "אלו", "בעלי", "אגדה", "שמושכין", "לבו", "של", "אדם", "כמים", "באגדה", "גבור", "זה", "בעל", "שמועות", "ואיש", "מלחמה", "זה", "שיודע", "לישא", "וליתן", "במלחמתה", "של", "תורה", "שופט", "זה", "דיין", "שדן", "דין", "אמת", "לאמיתו", "נביא", "כמשמעו", "קוסם", "זה", "מלך", "שנאמר", "(משלי", "טז,", "י)", "קסם", "על", "שפתי", "מלך", "זקן", "זה", "שראוי", "לישיבה"]

abbrev heart145 := (words.drop 22).take 6
abbrev next145 := (words.drop 28).take 4
abbrev bread145 := (words.drop 2).take 4
abbrev water145 := (words.drop 18).take 4

theorem textualCase  :
    ((words.drop 0).take 6 = ["כל", "משען", "לחם", "אלו", "בעלי", "תלמוד"] ∧
     (words.drop 16).take 6 = ["וכל", "משען", "מים", "אלו", "בעלי", "אגדה"]) ∧
    (bread145 = ["לחם","אלו","בעלי","תלמוד"] ∧ water145 = ["מים","אלו","בעלי","אגדה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["שמושכין", "לבו", "של", "אדם", "כמים", "באגדה"] ∧
     (words.drop 28).take 4 = ["גבור", "זה", "בעל", "שמועות"]) ∧
    (heart145 = ["שמושכין","לבו","של","אדם","כמים","באגדה"] ∧ next145 = ["גבור","זה","בעל","שמועות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadWaterAndTheTwoKindsOfLearning
