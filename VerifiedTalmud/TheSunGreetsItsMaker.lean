import VerifiedTalmud.Catalog
/-! 91b:5. To greet its Creator; the flag says whether the reason for the full path is the workers and travelers. For the workers and travelers. -/
namespace Talmud.TheSunGreetsItsMaker
open Catalog

def words : List String := ["א\"ל", "כדי", "ליתן", "שלום", "לקונה", "שנאמר", "(נחמיה", "ט,", "ו)", "וצבא", "השמים", "לך", "משתחוים", "א\"ל", "ותיתי", "עד", "פלגא", "דרקיע", "ותתן", "שלמא", "ותיעול", "משום", "פועלים", "ומשום", "עוברי", "דרכים"]

abbrev setsInWest2559 (forWorkers : Bool) : Bool := forWorkers

theorem textualCase  :
    ((words.drop 0).take 5 = ["א\"ל", "כדי", "ליתן", "שלום", "לקונה"]) ∧
    (setsInWest2559 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["ותיעול", "משום", "פועלים", "ומשום", "עוברי", "דרכים"]) ∧
    (setsInWest2559 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSunGreetsItsMaker
