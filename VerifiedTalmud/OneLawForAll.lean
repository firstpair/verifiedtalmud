import VerifiedTalmud.Catalog
/-! 84a:1. Equal law for all. Sight for sight, which is rejected. -/
namespace Talmud.OneLawForAll
open Catalog

def words : List String := ["קטן", "שהרג", "את", "הגדול", "וגדול", "שהרג", "את", "הקטן", "היכי", "קטלינן", "ליה", "התורה", "אמרה", "(ויקרא", "כד,", "כב)", "משפט", "אחד", "יהיה", "לכם", "משפט", "השוה", "לכולכם", "אלא", "נשמה", "שקיל", "מיניה", "נשמה", "אמר", "רחמנא", "נשקול", "מיניה", "ה\"נ", "נהורא", "שקיל", "מיניה", "נהורא", "אמר", "רחמנא", "נשקול", "מיניה:"]

abbrev penalty2946 (taken : String) : String := taken

theorem textualCase  :
    ((words.drop 11).take 9 = ["התורה", "אמרה", "(ויקרא", "כד,", "כב)", "משפט", "אחד", "יהיה", "לכם"]) ∧
    (penalty2946 "life" = "life") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 9 = ["ה\"נ", "נהורא", "שקיל", "מיניה", "נהורא", "אמר", "רחמנא", "נשקול", "מיניה:"]) ∧
    (penalty2946 "sight" = "sight") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneLawForAll
