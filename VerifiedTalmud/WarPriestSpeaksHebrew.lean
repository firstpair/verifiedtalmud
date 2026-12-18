import VerifiedTalmud.Catalog
/-! 42a:8. The sacred tongue. “The priest” is the one anointed for war. -/
namespace Talmud.WarPriestSpeaksHebrew
open Catalog

def words : List String := ["מתני׳", "משוח", "מלחמה", "בשעה", "שמדבר", "אל", "העם", "בלשון", "הקודש", "היה", "מדבר", "שנאמר", "'", "(דברים", "כ,", "ב)", "והיה", "כקרבכם", "אל", "המלחמה", "ונגש", "הכהן", "זה", "כהן", "משוח", "מלחמה", "(דברים", "כ,", "ב)", "ודבר", "אל", "העם"]

abbrev tongue2479 : String := "Hebrew"

theorem textualCase  :
    ((words.drop 1).take 10 = ["משוח", "מלחמה", "בשעה", "שמדבר", "אל", "העם", "בלשון", "הקודש", "היה", "מדבר"]) ∧
    (tongue2479 = "Hebrew") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["ונגש", "הכהן", "זה", "כהן", "משוח", "מלחמה"]) ∧
    (tongue2479.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarPriestSpeaksHebrew
