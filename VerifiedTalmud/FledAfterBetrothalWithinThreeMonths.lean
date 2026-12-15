import VerifiedTalmud.Catalog
/-! 37a:5. The first flag is the view that he is excommunicated, the second that he fled. One who stays with her is banned on either view; for one who fled the views divide. Rav Aḥa and Rafram are left unnamed: the catalog cannot settle which Rav Aḥa this is, and its two Rafram entries are identical. When a case came, Rafram ruled that his flight suffices: on the lenient view one who fled is not banned, on the strict view he is. -/
namespace Talmud.FledAfterBetrothalWithinThreeMonths
open Catalog

def words : List String := ["איתמר", "קדשה", "בתוך", "שלשה", "וברח", "פליגי", "בה", "רב", "אחא", "ורפרם", "חד", "אמר", "משמתינן", "ליה", "וחד", "אמר", "עירוקיה", "מסתייה", "הוה", "עובדא", "ואמר", "להו", "רפרם", "עירוקיה", "מסתייה:"]

abbrev banned (strictView fled : Bool) : Bool := !fled || strictView

theorem textualCase (s : Bool) :
    ((words.drop 10).take 4 = ["חד", "אמר", "משמתינן", "ליה"]) ∧
    (banned s false = true ∧ banned s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    ((words.drop 18).take 5 = ["הוה", "עובדא", "ואמר", "להו", "רפרם"]) ∧
    (banned false true = false ∧ banned true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FledAfterBetrothalWithinThreeMonths
