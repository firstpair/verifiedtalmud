import VerifiedTalmud.Catalog
/-! 50a:3. Zechariah. Asked. -/
namespace Talmud.PreciousAndCongealed
open Catalog

def words : List String := ["(זכריה", "יד,", "ו)", "והיה", "ביום", "ההוא", "לא", "יהיה", "אור", "יקרות", "וקפאון", "מאי", "יקרות", "וקפאון"]

abbrev asked3586 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 5 = ["לא", "יהיה", "אור", "יקרות", "וקפאון"]) ∧
    (asked3586 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["מאי", "יקרות", "וקפאון"]) ∧
    (asked3586 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreciousAndCongealed
