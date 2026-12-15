import VerifiedTalmud.Catalog
/-! 8a:7–8. The number counts the people treated in one act. Mitzvot are not performed in bundles, so only one at a time is permitted. It lists four: two sota women, two lepers, two slaves pierced, two heifers; for each, two at once is not permitted. -/
namespace Talmud.NoMitzvotInBundles
open Catalog

def paragraph7 : List String := ["ורותתת", "מי", "משקין", "והא", "אין", "עושין", "מצות", "חבילות", "חבילות"]
def paragraph8 : List String := ["דתנן", "אין", "משקין", "שתי", "סוטות", "כאחת", "ואין", "מטהרין", "שני", "מצורעין", "כאחת", "ואין", "רוצעין", "שני", "עבדים", "כאחת", "ואין", "עורפין", "שתי", "עגלות", "כאחת", "לפי", "שאין", "עושין", "מצות", "חבילות", "חבילות"]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (atOnce : Nat) : Bool := decide (atOnce ≤ 1)
abbrev listedRites : Nat := 4

theorem textualCase (n : Nat) :
    ((words.drop 3).take 6 = ["והא", "אין", "עושין", "מצות", "חבילות", "חבילות"]) ∧
    (permitted n = true ↔ n ≤ 1) := by
  refine ⟨by decide, ?_⟩
  simp [permitted]

theorem consequence  :
    ((words.drop 25).take 5 = ["ואין", "עורפין", "שתי", "עגלות", "כאחת"]) ∧
    (listedRites = 4 ∧ permitted 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoMitzvotInBundles
