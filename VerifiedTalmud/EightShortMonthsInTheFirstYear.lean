import VerifiedTalmud.Catalog
/-! 88a:1. For the twelve months of the first year, the Rabbis use eight months of twenty-nine days and four of thirty. This is two days shorter than the six-short-month scheme on 87b. Number weekdays from Sunday zero. With the next Nisan on Sunday, 352 days put the first Nisan on Friday. Adding thirty and twenty-nine days gives Monday for Sivan. -/
namespace Talmud.EightShortMonthsInTheFirstYear
open Catalog

def words : List String := ["לרבנן", "ח'", "חסרים", "עבוד"]

abbrev days861 (short : Nat) := 29 * short + 30 * (12-short)
abbrev fits861 (short nisan : Nat) := (nisan + days861 short) % 7 = 0

theorem textualCase  :
    ((words.drop 0).take 4 = ["לרבנן", "ח'", "חסרים", "עבוד"]) ∧
    (days861 8 = 352 ∧ days861 6 = days861 8 + 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 0).take 4 = ["לרבנן", "ח'", "חסרים", "עבוד"]) ∧
    (n < 7 → (fits861 8 n ↔ n = 5 ∧ (n+59)%7 = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold fits861 days861
  omega

end Talmud.EightShortMonthsInTheFirstYear
