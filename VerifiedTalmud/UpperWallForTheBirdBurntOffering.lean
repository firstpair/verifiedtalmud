import VerifiedTalmud.Catalog
/-! 65a:14–15. The flags mark a bird and a sin offering; true means above the red line. The blood is squeezed on the wall of the altar, and that is the upper wall. For an animal the sin offering is above and the burnt offering below; one might infer that the bird, whose sin offering is below, has its burnt offering below too, but the verse places it above. -/
namespace Talmud.UpperWallForTheBirdBurntOffering
open Catalog

def paragraph14 : List String := ["(ויקרא", "א,", "טו)", "ונמצה", "דמו", "כולו", "אל", "קיר", "המזבח", "ולא", "על", "קיר", "הכבש", "ולא", "על", "קיר", "ההיכל", "ואיזה", "זה", "זה", "קיר", "העליון"]
def paragraph15 : List String := ["או", "אינו", "אלא", "קיר", "התחתון", "ודין", "הוא", "מה", "בהמה", "שחטאתה", "למעלה", "עולתה", "למטה", "עוף", "שחטאתו", "למטה", "אינו", "דין", "שעולתו", "למטה"]

def words : List String := paragraph14 ++ paragraph15
abbrev aboveLine (isBird isSinOffering : Bool) : Bool := if isBird then !isSinOffering else isSinOffering

theorem textualCase  :
    ((words.drop 17).take 5 = ["ואיזה", "זה", "זה", "קיר", "העליון"]) ∧
    (aboveLine true false = true ∧ aboveLine true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 6 = ["מה", "בהמה", "שחטאתה", "למעלה", "עולתה", "למטה"]) ∧
    (aboveLine false true = true ∧ aboveLine false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperWallForTheBirdBurntOffering
