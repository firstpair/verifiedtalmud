import VerifiedTalmud.Catalog
/-! 9b:8. Moves. Shammai strict. -/
namespace Talmud.ShammaiStrictOnFestivalJoy
open Catalog

def words : List String := ["אבל", "מטהו", "מחלון", "לחלון", "וכו':", "אלמא", "גבי", "שמחת", "יו\"ט", "ב\"ש", "לחומרא", "וב\"ה", "לקולא"]

abbrev shammaiStrict4844 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "מטהו", "מחלון", "לחלון"]) ∧
    (shammaiStrict4844 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["גבי", "שמחת", "יו\"ט", "ב\"ש", "לחומרא", "וב\"ה", "לקולא"]) ∧
    (shammaiStrict4844 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaiStrictOnFestivalJoy
