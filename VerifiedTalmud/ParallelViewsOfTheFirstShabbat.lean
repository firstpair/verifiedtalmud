import VerifiedTalmud.Catalog
/-! 6b:8. Restrict the test to the bride in this baraita. The flags identify first intercourse and Shabbat. None leaves other circumstances open. The permission concerns that same first occasion. The paragraph presents this as a parallel tannaitic dispute. -/
namespace Talmud.ParallelViewsOfTheFirstShabbat
open Catalog

def words : List String := ["והני", "תנאי", "כי", "הני", "תנאי", "דתניא", "הכונס", "את", "הבתולה", "לא", "יבעול", "בתחלה", "בשבת", "וחכמים", "מתירין"]

abbrev ruling633 (sages first sabbath : Bool) : Option Bool := if first && sabbath then some sages else none

theorem textualCase (f s : Bool) :
    ((words.drop 6).take 7 = ["הכונס", "את", "הבתולה", "לא", "יבעול", "בתחלה", "בשבת"]) ∧
    (ruling633 false f s = some false ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (f s : Bool) :
    ((words.drop 13).take 2 = ["וחכמים", "מתירין"]) ∧
    (ruling633 true f s ≠ ruling633 false f s ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.ParallelViewsOfTheFirstShabbat
