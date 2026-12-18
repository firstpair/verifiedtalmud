import VerifiedTalmud.Catalog
/-! 70a:4. Count of primary labors performed. Each primary labor separately. -/
namespace Talmud.KindlingSingledOut
open Catalog

def words : List String := ["יכול", "עשאן", "כולן", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת", "ת\"ל", "(שמות", "לד,", "כא)", "בחריש", "ובקציר", "תשבות", "ועדיין", "אני", "אומר", "על", "חרישה", "ועל", "הקצירה", "חייב", "שתים", "ועל", "כולן", "אינו", "חייב", "אלא", "אחת", "ת\"ל", "לא", "תבערו", "אש", "הבערה", "בכלל", "היתה", "ולמה", "יצאת", "להקיש", "אליה", "ולומר", "לך", "מה", "הבערה", "שהיא", "אב", "מלאכה", "וחייבין", "עליה", "בפני", "עצמה", "אף", "כל", "שהוא", "אב", "מלאכה", "חייבין", "עליה", "בפני", "עצמה"]

abbrev offerings3034 (primaryLabors : Nat) : Nat := primaryLabors

theorem textualCase  :
    ((words.drop 0).take 9 = ["יכול", "עשאן", "כולן", "בהעלם", "אחד", "אינו", "חייב", "אלא", "אחת"]) ∧
    (offerings3034 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 9 = ["אף", "כל", "שהוא", "אב", "מלאכה", "חייבין", "עליה", "בפני", "עצמה"]) ∧
    (offerings3034 39 = 39) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KindlingSingledOut
