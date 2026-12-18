import VerifiedTalmud.Catalog
/-! 22a:9. From “in the day that he commanded”. Incidentally. -/
namespace Talmud.ByDayFromTheVerse
open Catalog

def words : List String := ["ביום", "(ויקרא", "ז,", "לח)", "מביום", "צוותו", "נפקא", "כדי", "נסבה"]

abbrev source2839 : String := "Leviticus 7:38"

theorem textualCase  :
    ((words.drop 0).take 7 = ["ביום", "(ויקרא", "ז,", "לח)", "מביום", "צוותו", "נפקא"]) ∧
    (source2839 = "Leviticus 7:38") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["כדי", "נסבה"]) ∧
    (source2839.length > 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ByDayFromTheVerse
