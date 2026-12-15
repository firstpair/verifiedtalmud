import VerifiedTalmud.Catalog
/-! 83a:9. Mar bar Rav Ashi: whenever he says he needs food, even against a hundred who say he does not. The flag marks his claim; the numbers count experts for and against feeding. “The heart knows its own bitterness.” Without his claim, the experts decide. -/
namespace Talmud.HeartKnowsItsOwnBitterness
open Catalog

def words : List String := ["מר", "בר", "רב", "אשי", "אמר", "כל", "היכא", "דאמר", "צריך", "אני", "אפי'", "איכא", "מאה", "דאמרי", "לא", "צריך", "לדידיה", "שמעינן", "שנאמר", "לב", "יודע", "מרת", "נפשו"]

abbrev feedHim (patientSaysNeed : Bool) (expertsFor expertsAgainst : Nat) : Bool := patientSaysNeed || decide (expertsAgainst < expertsFor)

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 5).take 5 = ["כל", "היכא", "דאמר", "צריך", "אני"]) ∧
    (feedHim true 0 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 19).take 4 = ["לב", "יודע", "מרת", "נפשו"]) ∧
    (feedHim false 2 1 = true ∧ feedHim false 0 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeartKnowsItsOwnBitterness
