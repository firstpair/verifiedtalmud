import VerifiedTalmud.Catalog
/-! 38a:1. The flag says whether he vowed from all products. He is a nazir only from all. -/
namespace Talmud.NazirFromAll
open Catalog

def words : List String := ["דלית", "ליה", "צירוף", "מכל", "אשר", "יעשה", "מאי", "דריש", "ביה", "אמר", "לך", "ההוא", "מיבעי", "ליה", "לעולם", "אינו", "נזיר", "עד", "שיזיר", "מכולן"]

abbrev nazir2899 (fromAll : Bool) : Bool := fromAll

theorem textualCase  :
    ((words.drop 3).take 6 = ["מכל", "אשר", "יעשה", "מאי", "דריש", "ביה"]) ∧
    (nazir2899 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["לעולם", "אינו", "נזיר", "עד", "שיזיר", "מכולן"]) ∧
    (nazir2899 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NazirFromAll
