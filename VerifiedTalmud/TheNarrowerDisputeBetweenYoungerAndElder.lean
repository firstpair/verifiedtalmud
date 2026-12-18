import VerifiedTalmud.Catalog
/-! 39b:1. Compare the younger brother’s action to the eldest brother’s halitza. True means the younger brother’s action is at least as good. Both opinions prefer his consummation in this account. Restrict the choice to immediately available brothers. The test for equal standing in halitza does not assume a duty to wait. -/
namespace Talmud.TheNarrowerDisputeBetweenYoungerAndElder
open Catalog

def words : List String := ["אית", "דאמרי", "בביאה", "כולי", "עלמא", "לא", "פליגי", "דביאת", "קטן", "עדיפא", "כי", "פליגי", "בחליצת", "קטן"]

abbrev preference1605 (marriage elderPriority : Bool) := marriage || !elderPriority

theorem textualCase (p : Bool) :
    ((words.drop 2).take 8 = ["בביאה", "כולי", "עלמא", "לא", "פליגי", "דביאת", "קטן", "עדיפא"]) ∧
    (preference1605 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    ((words.drop 10).take 4 = ["כי", "פליגי", "בחליצת", "קטן"]) ∧
    (preference1605 m true ≠ preference1605 m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheNarrowerDisputeBetweenYoungerAndElder
