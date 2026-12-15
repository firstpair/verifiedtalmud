import VerifiedTalmud.Catalog
/-! 18a:5. True in the second argument means the High Priest acts. Otherwise his widow receives the rite. Only levirate marriage encounters his prohibition on marrying a widow. -/
namespace Talmud.TheHighPriestAndTheDirectionOfLevirateMarriage
open Catalog

def words : List String := ["מתני׳", "כהן", "גדול", "דן", "ודנין", "אותו", "מעיד", "ומעידין", "אותו", "חולץ", "וחולצין", "לאשתו", "ומייבמין", "את", "אשתו", "אבל", "הוא", "אינו", "מייבם", "מפני", "שהוא", "אסור", "באלמנה"]

abbrev available (marriage priestActs : Bool) := !(marriage && priestActs)

theorem textualCase (a : Bool) :
    ((words.drop 9).take 3 = ["חולץ", "וחולצין", "לאשתו"]) ∧
    (available false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (m : Bool) :
    ((words.drop 12).take 11 = ["ומייבמין", "את", "אשתו", "אבל", "הוא", "אינו", "מייבם", "מפני", "שהוא", "אסור", "באלמנה"]) ∧
    ((available m true ≠ available m false) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheHighPriestAndTheDirectionOfLevirateMarriage
