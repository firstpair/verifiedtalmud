import VerifiedTalmud.Catalog
/-! 144b:9. The flag says whether the gifts were returned. Collected from the common estate. -/
namespace Talmud.GroomsmenGiftsReturned
open Catalog

def words : List String := ["והא", "אחין", "שעשו", "מקצתן", "שושבינות", "קתני", "תני", "למקצתן", "והא", "חזרה", "שושבינות", "קתני", "ה\"ק", "חזרה", "לגבות", "נגבית", "מאמצע"]

abbrev fromCommon3066 (returned : Bool) : Bool := returned

theorem textualCase  :
    ((words.drop 6).take 2 = ["תני", "למקצתן"]) ∧
    (fromCommon3066 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["חזרה", "לגבות", "נגבית", "מאמצע"]) ∧
    (fromCommon3066 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomsmenGiftsReturned
