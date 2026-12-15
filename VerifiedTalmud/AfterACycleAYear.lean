import VerifiedTalmud.Catalog
/-! 77a:6. “After” a seven-year cycle means a further year must pass before the bill takes effect. “After” a year of twelve months means a further month; and after a month, a further week. -/
namespace Talmud.AfterACycleAYear
open Catalog

def words : List String := ["ת\"ר", "לאחר", "שבוע", "שנה", "לאחר", "שנה", "חדש", "לאחר", "חדש", "שבת"]

abbrev yearsUntilValid (cycleYears : Nat) : Nat := cycleYears + 1
abbrev monthsUntilValid (months : Nat) : Nat := months + 1

theorem textualCase  :
    ((words.drop 1).take 3 = ["לאחר", "שבוע", "שנה"]) ∧
    (yearsUntilValid 7 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["לאחר", "שנה", "חדש"]) ∧
    (monthsUntilValid 12 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterACycleAYear
