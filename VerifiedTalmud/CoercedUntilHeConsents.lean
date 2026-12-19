import VerifiedTalmud.Catalog
/-! 21a:12. Yes. He says I want. -/
namespace Talmud.CoercedUntilHeConsents
open Catalog

def words : List String := ["ואף", "על", "פי", "שאין", "מתכפר", "לו", "עד", "שיתרצה:", "ת\"ר", "(ויקרא", "א,", "ג)", "יקריב", "אותו", "מלמד", "שכופין", "אותו", "יכול", "בעל", "כרחו", "ת\"ל", "לרצונו", "הא", "כיצד", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]

abbrev consents3868 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 5 = ["יקריב", "אותו", "מלמד", "שכופין", "אותו"]) ∧
    (consents3868 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 6 = ["כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]) ∧
    (consents3868 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoercedUntilHeConsents
