import VerifiedTalmud.Catalog
/-! 58b:1. Widow denotes establishing her boundary and judge denotes the true Judge. For the second category the standing house prompts Proverbs 15 and the ruin prompts Psalm 94. -/
namespace Talmud.HousesStandingAndRuined
open Catalog

def words : List String := ["ת\"ר", "הרואה", "בתי", "ישראל", "בישובן", "אומר", "ברוך", "מציב", "גבול", "אלמנה", "בחורבנן", "אומר", "ברוך", "דיין", "האמת", "בתי", "עובדי", "כוכבים", "בישובן", "אומר", "(משלי", "טו,", "כה)", "בית", "גאים", "יסח", "ה'", "בחורבנן", "אומר", "(תהלים", "צד,", "א)", "אל", "נקמות", "ה'", "אל", "נקמות", "הופיע"]

abbrev response558 (israel inhabited : Bool) := if israel then (if inhabited then "widow" else "judge") else (if inhabited then "Proverbs" else "Psalms")

theorem textualCase  :
    ((words.drop 2).take 13 = ["בתי", "ישראל", "בישובן", "אומר", "ברוך", "מציב", "גבול", "אלמנה", "בחורבנן", "אומר", "ברוך", "דיין", "האמת"]) ∧
    (response558 true true = "widow" ∧ response558 true false = "judge") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["בתי", "עובדי", "כוכבים", "בישובן", "אומר"] ∧
     (words.drop 27).take 5 = ["בחורבנן", "אומר", "(תהלים", "צד,", "א)"]) ∧
    (response558 false true = "Proverbs" ∧ response558 false false = "Psalms") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HousesStandingAndRuined
