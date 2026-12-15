import VerifiedTalmud.Catalog
/-! 2a:11. Compare two candidate readings of Eliezer ben Yaakov without choosing a numbered identity. Both reject work for profit alone. One extension allows all loss prevention. The other excludes strenuous effort even then. -/
namespace Talmud.ProfitAndExertionAreSeparate
open Catalog

def words : List String := ["אימור", "דשמעת", "ליה", "לרבי", "אליעזר", "הרווחה", "דלא", "טירחא", "במקום", "פסידא", "מי", "שמעת", "ליה"]

abbrev ban (strict loss strenuous : Bool) := !loss || (strict && strenuous)

theorem textualCase (h : Bool) :
    ((words.drop 0).take 7 = ["אימור", "דשמעת", "ליה", "לרבי", "אליעזר", "הרווחה", "דלא"]) ∧
    (ban true false h = ban false false h ∧ ban true false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (l h : Bool) :
    ((words.drop 7).take 6 = ["טירחא", "במקום", "פסידא", "מי", "שמעת", "ליה"]) ∧
    (ban true l h ≠ ban false l h ↔ l = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

end Talmud.ProfitAndExertionAreSeparate
