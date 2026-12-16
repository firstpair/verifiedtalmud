import VerifiedTalmud.Catalog
/-! 41a:12. The previous answer confines completion of the fast to the Hanukkah and Purim cases. Friday denotes the distinct Ninth of Av case in this discussion. The fragment introduces support for the narrower reading. The following argument tests whether the broad reading would already decide the Friday question. -/
namespace Talmud.AReservationAboutFridayFasting
open Catalog

def words : List String := ["הכי", "נמי", "מסתברא"]

abbrev scope586 (allCases friday : Bool) := allCases || !friday

theorem textualCase (f : Bool) :
    ((words.drop 0).take 3 = ["הכי", "נמי", "מסתברא"]) ∧
    (scope586 true f ≠ scope586 false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    ((words.drop 0).take 3 = ["הכי", "נמי", "מסתברא"]) ∧
    (scope586 a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AReservationAboutFridayFasting
