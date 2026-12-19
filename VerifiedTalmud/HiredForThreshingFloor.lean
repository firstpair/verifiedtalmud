import VerifiedTalmud.Catalog
/-! 86b:7. Threshing. A dinar. -/
namespace Talmud.HiredForThreshingFloor
open Catalog

def words : List String := ["ת\"ש", "השוכר", "את", "הפועל", "לעשות", "עמו", "לגורן", "היום", "בדינר"]

abbrev dinar5400 : Nat := 1

theorem textualCase  :
    ((words.drop 1).take 6 = ["השוכר", "את", "הפועל", "לעשות", "עמו", "לגורן"]) ∧
    (dinar5400 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["היום", "בדינר"]) ∧
    (dinar5400 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiredForThreshingFloor
