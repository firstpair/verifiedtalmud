import VerifiedTalmud.Catalog
/-! 52b:3. Not returned. Firstborn share, husband. -/
namespace Talmud.NotReturnedInJubilee
open Catalog

def words : List String := ["מתני׳", "ואלו", "שאין", "חוזרין", "ביובל", "הבכורה", "והיורש", "את", "אשתו", "והמייבם", "את", "אשת", "אחיו"]

abbrev returns5043 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 4 = ["ואלו", "שאין", "חוזרין", "ביובל"]) ∧
    (returns5043 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["הבכורה", "והיורש", "את", "אשתו"]) ∧
    (returns5043 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotReturnedInJubilee
