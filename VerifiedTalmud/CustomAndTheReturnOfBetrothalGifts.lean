import VerifiedTalmud.Catalog
/-! 145a:8. Restrict the custom clause to the later presents. The other category denotes the original betrothal money in the interpretation under discussion. Compare an unrestricted application of the local custom with the reply limiting it to gifts. -/
namespace Talmud.CustomAndTheReturnOfBetrothalGifts
open Catalog

def words : List String := ["והא", "מקום", "שנהגו", "להחזיר", "מחזירין", "קתני", "הכי", "קאמר", "וסבלונות", "ודאי", "מקום", "שנהגו", "להחזיר", "מחזירין"]

abbrev returns74 (gifts custom : Bool) := gifts && custom

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["והא", "מקום", "שנהגו", "להחזיר", "מחזירין", "קתני"] ∧
     (words.drop 6).take 8 = ["הכי", "קאמר", "וסבלונות", "ודאי", "מקום", "שנהגו", "להחזיר", "מחזירין"]) ∧
    (returns74 true c = c ∧ returns74 false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g c : Bool) :
    ((words.drop 8).take 6 = ["וסבלונות", "ודאי", "מקום", "שנהגו", "להחזיר", "מחזירין"]) ∧
    ((returns74 g c ≠ c) ↔ g = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.CustomAndTheReturnOfBetrothalGifts
