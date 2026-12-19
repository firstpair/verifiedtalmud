import VerifiedTalmud.Catalog
/-! 83b:1–2. No burning. The flag says whether paschal; burned. -/
namespace Talmud.BonesFoundStripped
open Catalog

def paragraph1 : List String := ["שמצאן", "צבורין", "צבורין", "ומהן", "חלוצין", "עצמות", "קדשים", "דאין", "בהן", "משום", "שבירת", "העצם", "לכולהו", "הוה", "חליץ", "להו", "ואכיל", "להו", "ולא", "בעי", "שריפה"]
def paragraph2 : List String := ["עצמות", "הפסח", "דיש", "בהן", "משום", "שבירת", "העצם", "דילמא", "הני", "דחלצינהו", "ולהנך", "לא", "חלצינהו", "ובעי", "שריפה"]

def words : List String := paragraph1 ++ paragraph2
abbrev burn4864 (paschal : Bool) : Bool := paschal

theorem textualCase  :
    ((words.drop 5).take 7 = ["עצמות", "קדשים", "דאין", "בהן", "משום", "שבירת", "העצם"]) ∧
    (burn4864 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["עצמות", "הפסח", "דיש", "בהן", "משום", "שבירת", "העצם"]) ∧
    (burn4864 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BonesFoundStripped
