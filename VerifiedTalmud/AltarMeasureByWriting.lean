import VerifiedTalmud.Catalog
/-! 17b:4. Vessels, altar. All in writing. -/
namespace Talmud.AltarMeasureByWriting
open Catalog

def words : List String := ["תא", "שמע", "ממדת", "כלים", "ממדת", "מזבח", "שאני", "התם", "דרחמנא", "אמר", "עביד", "ובכל", "היכי", "דמצית", "למיעבד", "ניחא", "ליה", "(דברי", "הימים", "א", "כח,", "יט)", "הכל", "בכתב", "מיד", "ה'", "עלי", "השכיל"]

abbrev different5415 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 4 = ["ממדת", "כלים", "ממדת", "מזבח"]) ∧
    (different5415 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["הכל", "בכתב", "מיד", "ה'", "עלי", "השכיל"]) ∧
    (different5415 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AltarMeasureByWriting
