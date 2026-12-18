import VerifiedTalmud.Catalog
/-! The objection at 32b:24 asks why another visitor would be different. Model a presumption about departure, leaving actual departure unknown. The answer contrasts an apprentice with another visitor. Assume the described difference in deference. This tests the proposed explanation of the distinction. -/
namespace Talmud.TheApprenticesDeparture
open Catalog

def earlier : List String := ["ומשום", "דרבו", "מסרהב", "בו", "לצאת", "למיקטליה", "קאי", "כסבור", "יצא", "אי", "הכי", "אחר", "נמי"]
def later : List String := ["אחר", "לית", "ליה", "אימתא", "דרביה", "האי", "אית", "ליה", "אימתא", "דרביה"]

abbrev presumed1899 (urged deference : Bool) := urged && deference

theorem textualCase (d : Bool) :
    (earlier.drop 7 = ["כסבור","יצא","אי","הכי","אחר","נמי"] ∧ later.take 1 = ["אחר"]) ∧
    (presumed1899 true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    (later.take 5 = ["אחר","לית","ליה","אימתא","דרביה"] ∧ later.drop 5 = ["האי","אית","ליה","אימתא","דרביה"]) ∧
    (presumed1899 u true ≠ presumed1899 u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheApprenticesDeparture
