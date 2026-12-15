import VerifiedTalmud.Catalog
/-! 58a:8. For Sages of Israel: Who has shared of His wisdom with those who fear Him; for sages of the nations: Who has given of His wisdom to His creatures. The flags mark Israel and a sage. For kings of Israel: Who has shared of His glory; for kings of the nations: Who has given of His glory to His creatures. -/
namespace Talmud.BlessingsOnSeeingSagesAndKings
open Catalog

def words : List String := ["ת\"ר", "הרואה", "חכמי", "ישראל", "אומר", "ברוך", "שחלק", "מחכמתו", "ליראיו", "חכמי", "עובדי", "כוכבים", "אומר", "ברוך", "שנתן", "מחכמתו", "לבריותיו", "הרואה", "מלכי", "ישראל", "אומר", "ברוך", "שחלק", "מכבודו", "ליראיו", "מלכי", "עובדי", "כוכבים", "אומר", "ברוך", "שנתן", "מכבודו", "לבריותיו"]

abbrev blessing (israel sage : Bool) : String := if sage then (if israel then "shared of His wisdom" else "given of His wisdom") else (if israel then "shared of His glory" else "given of His glory")

theorem textualCase  :
    ((words.drop 1).take 8 = ["הרואה", "חכמי", "ישראל", "אומר", "ברוך", "שחלק", "מחכמתו", "ליראיו"]) ∧
    (blessing true true = "shared of His wisdom" ∧ blessing false true = "given of His wisdom") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["הרואה", "מלכי", "ישראל", "אומר", "ברוך", "שחלק", "מכבודו", "ליראיו"]) ∧
    (blessing true false = "shared of His glory" ∧ blessing false false = "given of His glory") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingsOnSeeingSagesAndKings
