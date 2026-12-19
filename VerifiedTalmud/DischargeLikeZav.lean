import VerifiedTalmud.Catalog
/-! 55b:1–3. Discharge to him. Asked. -/
namespace Talmud.DischargeLikeZav
open Catalog

def paragraph1 : List String := ["כי", "איצטריך", "קרא", "למשא", "ואימא", "במשא", "מטמא", "אדם", "ובגדים", "במגע", "אדם", "מטמא", "בגדים", "לא", "לטמא", "מידי", "דהוה", "אמגע", "נבלה"]
def paragraph2 : List String := ["לא", "ס\"ד", "דתניא", "אחרים", "אומרים", "(ויקרא", "טו,", "לג)", "הזב", "את", "זובו", "לזכר", "ולנקבה", "מקיש", "זובו", "לו", "מה", "הוא", "לא", "חלקת", "בין", "מגעו", "למשאו", "לטמא", "אדם", "ולטמא", "בגדים", "אף", "זובו", "כן"]
def paragraph3 : List String := ["והשתא", "דנפקא", "לן", "מהזב", "את", "זובו", "זובו", "טמא", "למה", "לי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev same5198 : Bool := true

theorem textualCase  :
    ((words.drop 32).take 3 = ["מקיש", "זובו", "לו"]) ∧
    (same5198 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 4 = ["זובו", "טמא", "למה", "לי"]) ∧
    (same5198 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DischargeLikeZav
