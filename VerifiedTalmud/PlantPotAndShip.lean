import VerifiedTalmud.Catalog
/-! 8a:1–2. Moves. The flag says whether ship; air separates. -/
namespace Talmud.PlantPotAndShip
open Catalog

def paragraph1 : List String := ["העשויה", "לברוח", "אבל", "עציץ", "שאינו", "עשוי", "לברוח", "לא"]
def paragraph2 : List String := ["אי", "נמי", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "בספינה", "דלא", "מפסיק", "אוירא", "דמיא", "כי", "ארעא", "סמיכתא", "דמיא", "אבל", "עציץ", "דמפסיק", "אוירא", "לא"]

def words : List String := paragraph1 ++ paragraph2
abbrev landLike5355 (ship : Bool) : Bool := ship

theorem textualCase  :
    ((words.drop 0).take 2 = ["העשויה", "לברוח"]) ∧
    (landLike5355 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 5 = ["אבל", "עציץ", "דמפסיק", "אוירא", "לא"]) ∧
    (landLike5355 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlantPotAndShip
