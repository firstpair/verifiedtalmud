import VerifiedTalmud.Catalog
/-! 101a:13. The flag says whether the judges are laymen. Even three laymen. -/
namespace Talmud.EvenThreeLaymen
open Catalog

def words : List String := ["ות\"ק", "האי", "זקני", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לרבויי", "אפילו", "שלשה", "הדיוטות"]

abbrev valid3378 (laymen : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ות\"ק", "האי", "זקני", "מאי", "עביד", "ליה"]) ∧
    (valid3378 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["מיבעי", "ליה", "לרבויי", "אפילו", "שלשה", "הדיוטות"]) ∧
    (valid3378 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenThreeLaymen
