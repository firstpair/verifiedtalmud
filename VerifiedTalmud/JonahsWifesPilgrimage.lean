import VerifiedTalmud.Catalog
/-! 96b:2. The flag says whether the act was optional. Optional, here too. -/
namespace Talmud.JonahsWifesPilgrimage
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "אשתו", "של", "יונה", "היתה", "עולה", "לרגל", "ולא", "מיחו", "בה", "מי", "איכא", "למ\"ד", "רגל", "לאו", "מצות", "עשה", "שהזמן", "גרמא", "הוא", "אלא", "קסבר", "רשות", "הכא", "נמי", "רשות"]

abbrev obligatory3000 (optional : Bool) : Bool := !optional

theorem textualCase  :
    ((words.drop 4).take 9 = ["אשתו", "של", "יונה", "היתה", "עולה", "לרגל", "ולא", "מיחו", "בה"]) ∧
    (obligatory3000 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["אלא", "קסבר", "רשות", "הכא", "נמי", "רשות"]) ∧
    (obligatory3000 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JonahsWifesPilgrimage
