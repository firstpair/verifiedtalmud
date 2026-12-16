import VerifiedTalmud.Catalog
/-! 12b:13. Under the proposed interpretation the two expressions stand for explicit assent and explicit refusal. Silence is outside this test. The inference carries through the page break and is challenged on 13a. Treating the earlier clause as unconditional would erase the difference even for explicit refusal. This is a reductio. -/
namespace Talmud.TestingTheMeaningOfSheWanted
open Catalog

def words : List String := ["מאי", "רצתה", "ומאי", "לא", "רצתה", "אילימא", "רצתה", "דאמרה", "אין", "לא", "רצתה", "דאמרה", "לא", "מכלל", "דרישא"]

abbrev reading672 (early yes : Bool) := early || yes

theorem textualCase (y : Bool) :
    ((words.drop 5).take 8 = ["אילימא", "רצתה", "דאמרה", "אין", "לא", "רצתה", "דאמרה", "לא"]) ∧
    (reading672 false y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    ((words.drop 13).take 2 = ["מכלל", "דרישא"]) ∧
    (reading672 true false = reading672 true true ∧ reading672 false false ≠ reading672 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestingTheMeaningOfSheWanted
