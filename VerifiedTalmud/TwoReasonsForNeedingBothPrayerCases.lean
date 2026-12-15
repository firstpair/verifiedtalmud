import VerifiedTalmud.Catalog
/-! 21b:1. The hypothetical exception discounts private prayer when encountering a congregation. The passage signals that this inference fails. Hold both settings constant and vary whether prayer has begun. The second proposed distinction separates cases the first treats identically. -/
namespace Talmud.TwoReasonsForNeedingBothPrayerCases
open Catalog

def words : List String := ["או", "צבור", "וצבור", "אבל", "יחיד", "לגבי", "צבור", "כמאן", "דלא", "צלי", "דמי", "קמ\"ל", "ואי", "אשמעינן", "הכא", "משום", "דלא", "אתחיל", "בה", "אבל", "התם", "דאתחיל", "בה", "אימא", "לא", "צריכא"]

abbrev countFirst78 (privateFirst publicNow : Bool) := !(privateFirst && publicNow)
abbrev allowChange78 (started : Bool) := !started

theorem textualCase (p c : Bool) :
    ((words.drop 0).take 12 = ["או", "צבור", "וצבור", "אבל", "יחיד", "לגבי", "צבור", "כמאן", "דלא", "צלי", "דמי", "קמ\"ל"]) ∧
    (countFirst78 p c = false ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 15).take 11 = ["משום", "דלא", "אתחיל", "בה", "אבל", "התם", "דאתחיל", "בה", "אימא", "לא", "צריכא"]) ∧
    ((countFirst78 p c, allowChange78 true) ≠ (countFirst78 p c, allowChange78 false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.TwoReasonsForNeedingBothPrayerCases
