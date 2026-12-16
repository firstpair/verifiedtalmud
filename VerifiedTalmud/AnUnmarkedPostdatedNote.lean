import VerifiedTalmud.Catalog
/-! 171b:1. The date must be late without itself disclosing the delay. A visibly displaced date such as Shabbat falls outside this particular disagreement. -/
namespace Talmud.AnUnmarkedPostdatedNote
open Catalog

def words : List String := ["לא", "נחלקו", "אלא", "בשטר", "מאוחר", "בעלמא"]

abbrev disputed384 (late visible : Bool) := late && !visible

theorem textualCase (l v : Bool) :
    ((words.drop 0).take 6 = ["לא", "נחלקו", "אלא", "בשטר", "מאוחר", "בעלמא"]) ∧
    (disputed384 l v = true ↔ l = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

theorem consequence (l : Bool) :
    ((words.drop 3).take 3 = ["בשטר", "מאוחר", "בעלמא"]) ∧
    (disputed384 l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AnUnmarkedPostdatedNote
