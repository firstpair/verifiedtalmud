import VerifiedTalmud.Catalog
/-! 24a:12. Not less than two years before the Jubilee. Not less than one year after the Jubilee. -/
namespace Talmud.YearsBeforeAndAfterTheJubilee
open Catalog

def words : List String := ["מתני׳", "אין", "מקדישין", "לפני", "היובל", "פחות", "משתי", "שנים", "ולא", "גואלין", "אחר", "היובל", "פחות", "משנה", "אחת", "אין", "מחשבין", "חדשים", "להקדש", "אבל", "הקדש", "מחשב", "חדשים:"]

abbrev minBeforeJubilee : Nat := 2
abbrev minAfterJubilee : Nat := 1

theorem textualCase (n : Nat) :
    ((words.drop 1).take 7 = ["אין", "מקדישין", "לפני", "היובל", "פחות", "משתי", "שנים"]) ∧
    (n < minBeforeJubilee → n ≤ 1) := by
  refine ⟨by decide, ?_⟩
  unfold minBeforeJubilee
  omega

theorem consequence (n : Nat) :
    ((words.drop 8).take 7 = ["ולא", "גואלין", "אחר", "היובל", "פחות", "משנה", "אחת"]) ∧
    (n < minAfterJubilee → n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold minAfterJubilee
  omega

end Talmud.YearsBeforeAndAfterTheJubilee
