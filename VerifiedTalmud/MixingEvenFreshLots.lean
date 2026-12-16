import VerifiedTalmud.Catalog
/-! 59b:16. Within a sale tied to one lot, mixing is forbidden for either value of the freshness flag. Restrict the inquiry to this mixing prohibition alone. -/
namespace Talmud.MixingEvenFreshLots
open Catalog

def words : List String := ["מתני׳", "אין", "מערבין", "פירות", "בפירות", "אפי'", "חדשים", "בחדשים"]

abbrev forbidden512 (mix _bothNew : Bool) := mix

theorem textualCase (n : Bool) :
    ((words.drop 1).take 4 = ["אין", "מערבין", "פירות", "בפירות"]) ∧
    (forbidden512 true n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (m : Bool) :
    ((words.drop 5).take 3 = ["אפי'", "חדשים", "בחדשים"]) ∧
    (forbidden512 m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MixingEvenFreshLots
