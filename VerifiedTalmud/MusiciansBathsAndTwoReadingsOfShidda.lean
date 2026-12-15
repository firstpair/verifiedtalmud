import VerifiedTalmud.Catalog
/-! 68a:5. The passage identifies musical instruments and then pools and baths. Both regional readings preserve these two glosses. The Babylonian gloss refers to male and female demons. The western gloss refers to carriages. The flag selects the western reading. -/
namespace Talmud.MusiciansBathsAndTwoReadingsOfShidda
open Catalog

def words : List String := ["(קהלת", "ב,", "ח)", "עשיתי", "לי", "שרים", "ושרות", "ותענוגות", "בני", "האדם", "שדה", "ושדות", "שרים", "ושרות", "אלו", "מיני", "זמר", "ותענוגות", "בני", "האדם", "אלו", "בריכות", "ומרחצאות", "שדה", "ושדות", "הכא", "תרגימו", "שידה", "ושידתין", "במערבא", "אמרי", "שידתא"]

abbrev glosses (west : Bool) := ["instruments","pools and baths",if west then "carriages" else "demons"]

theorem textualCase (w : Bool) :
    ((words.drop 12).take 5 = ["שרים", "ושרות", "אלו", "מיני", "זמר"] ∧
     (words.drop 17).take 6 = ["ותענוגות", "בני", "האדם", "אלו", "בריכות", "ומרחצאות"]) ∧
    ((glosses w).take 2 = ["instruments","pools and baths"]) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 25).take 7 = ["הכא", "תרגימו", "שידה", "ושידתין", "במערבא", "אמרי", "שידתא"]) ∧
    ((glosses false).drop 2 = ["demons"] ∧ (glosses true).drop 2 = ["carriages"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MusiciansBathsAndTwoReadingsOfShidda
