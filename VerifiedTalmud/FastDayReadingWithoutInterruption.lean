import VerifiedTalmud.Catalog
/-! 30b:6. The first flag marks the morning, the second a fast day. The proposal reads the weekly portion in the morning, so the fast-day portion is not read then. In the afternoon service the portion of the fast day is read. -/
namespace Talmud.FastDayReadingWithoutInterruption
open Catalog

def words : List String := ["ובתעניות", "למה", "לי", "הפסקה", "ליקרי", "מצפרא", "בענינא", "דיומא", "ובמנחה", "בתעניתא", "מסייע", "ליה", "לר\"ה", "דאמר", "ר\"ה", "מצפרא", "כינופיא"]

abbrev readsFastPortion (morning fastDay : Bool) : Bool := fastDay && !morning

theorem textualCase (f : Bool) :
    ((words.drop 4).take 4 = ["ליקרי", "מצפרא", "בענינא", "דיומא"]) ∧
    (readsFastPortion true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 8).take 2 = ["ובמנחה", "בתעניתא"]) ∧
    (readsFastPortion false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FastDayReadingWithoutInterruption
