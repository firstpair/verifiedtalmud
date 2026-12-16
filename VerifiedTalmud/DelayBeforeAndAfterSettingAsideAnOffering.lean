import VerifiedTalmud.Catalog
/-! 6a:10. Assume an unfulfilled vow past the deadline. Holding back a designated animal fits both the narrow proposal and the fuller rule. Including the unfulfilled verbal commitment changes the result precisely before designation. -/
namespace Talmud.DelayBeforeAndAfterSettingAsideAnOffering
open Catalog

def words : List String := ["ואי", "אשמעינן", "אפריש", "ולא", "אקריב", "דקא", "משהי", "ליה", "גביה", "אבל", "אמר", "ולא", "אפריש", "אימא", "דיבורא", "לא", "כלום", "הוא", "צריכא"]

abbrev delay123 (speechIncluded setAside : Bool) := setAside || speechIncluded

theorem textualCase (s : Bool) :
    ((words.drop 0).take 9 = ["ואי", "אשמעינן", "אפריש", "ולא", "אקריב", "דקא", "משהי", "ליה", "גביה"]) ∧
    (delay123 s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    ((words.drop 9).take 10 = ["אבל", "אמר", "ולא", "אפריש", "אימא", "דיבורא", "לא", "כלום", "הוא", "צריכא"]) ∧
    (delay123 true a ≠ delay123 false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DelayBeforeAndAfterSettingAsideAnOffering
