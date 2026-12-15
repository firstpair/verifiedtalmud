import VerifiedTalmud.Catalog
/-! 51a:7. In the explanation of Rabban Gamliel, false for the second flag selects another maamar. Here success means any effect. Here success means acquiring the entire residual bond. Failure of this stronger test leaves partial effect open. -/
namespace Talmud.TwoOrdersOfLevirateEffectiveness
open Catalog

def words : List String := ["והאי", "ביאה", "פסולה", "עדיפא", "ממאמר", "וגריעא", "ממאמר", "עדיפא", "ממאמר", "דאילו", "מאמר", "אחר", "מאמר", "לא", "מהני", "ואילו", "ביאה", "אחר", "מאמר", "מהני", "וגריעא", "ממאמר", "דאילו", "מאמר", "אחר", "הגט", "קני", "לכוליה", "שיורא", "דגט", "ואילו", "ביאה", "אחר", "הגט", "לא", "קניא", "ליה", "לכוליה", "שיורא", "דגט"]

abbrev succeeds (afterGet intercourse : Bool) := xor afterGet intercourse

theorem textualCase (i : Bool) :
    ((words.drop 7).take 13 = ["עדיפא", "ממאמר", "דאילו", "מאמר", "אחר", "מאמר", "לא", "מהני", "ואילו", "ביאה", "אחר", "מאמר", "מהני"]) ∧
    (succeeds false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 23).take 17 = ["מאמר", "אחר", "הגט", "קני", "לכוליה", "שיורא", "דגט", "ואילו", "ביאה", "אחר", "הגט", "לא", "קניא", "ליה", "לכוליה", "שיורא", "דגט"]) ∧
    (succeeds true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoOrdersOfLevirateEffectiveness
