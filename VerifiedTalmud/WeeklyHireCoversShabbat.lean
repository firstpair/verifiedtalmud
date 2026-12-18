import VerifiedTalmud.Catalog
/-! 37b:1. The flag says whether hired weekly or longer. Responsible. -/
namespace Talmud.WeeklyHireCoversShabbat
open Catalog

def words : List String := ["אם", "אבדו", "אינו", "חייב", "באחריותן", "ואם", "היה", "שכיר", "שבת", "שכיר", "חדש", "שכיר", "שנה", "שכיר", "שבוע", "נותן", "לו", "שכר", "שבת", "לפיכך", "אם", "אבדו", "חייב", "באחריותן"]

abbrev responsible3439 (weekly : Bool) : Bool := weekly

theorem textualCase  :
    ((words.drop 0).take 5 = ["אם", "אבדו", "אינו", "חייב", "באחריותן"]) ∧
    (responsible3439 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["לפיכך", "אם", "אבדו", "חייב", "באחריותן"]) ∧
    (responsible3439 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeeklyHireCoversShabbat
