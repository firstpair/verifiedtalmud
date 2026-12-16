import VerifiedTalmud.Catalog
/-! 20a:4. For the two cases compared at nightfall, vigilance supplies the missing ground for lowering a whole animal. The answer distinguishes pieces from a whole roast even when both ovens are sealed, and likewise when both are open. -/
namespace Talmud.WholeRoastAndTheWatchfulGroup
open Catalog

def words : List String := ["משלשלין", "את", "הפסח:", "מ\"ט", "משום", "דבני", "חבורה", "זריזין", "הן", "הא", "לאו", "הכי", "לא", "והאמר", "מר", "גדיא", "בין", "שריק", "בין", "לא", "שריק", "שפיר", "דמי", "התם", "מינתח", "הכא", "לא", "מינתח:"]

abbrev lower835 (cut vigilant _sealed : Bool) := cut || vigilant

theorem textualCase (vigilant closed : Bool) :
    ((words.drop 4).take 5 = ["משום", "דבני", "חבורה", "זריזין", "הן"]) ∧
    (lower835 false vigilant closed = true ↔ vigilant = true) := by
  refine ⟨by decide, ?_⟩
  cases vigilant <;> cases closed <;> decide

theorem consequence (closed : Bool) :
    ((words.drop 15).take 8 = ["גדיא", "בין", "שריק", "בין", "לא", "שריק", "שפיר", "דמי"] ∧
     (words.drop 23).take 5 = ["התם", "מינתח", "הכא", "לא", "מינתח:"]) ∧
    (lower835 true false closed = true ∧ lower835 false false closed = false) := by
  refine ⟨by decide, ?_⟩
  cases closed <;> decide

end Talmud.WholeRoastAndTheWatchfulGroup
