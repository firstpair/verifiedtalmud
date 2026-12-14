import VerifiedTalmud.Catalog
/-! 104b:6–8. The amount is in kav of seed; land is returned for an excess of nine kav, or for any excess when the buyer’s own field adjoins it. Rav Ashi asks what separates the fields, and the question is left open. The first input selects his version; the numbers are a quarter-kav allowance and the excess. Ravin bar Rav Naḥman has no catalog entry. -/
namespace Talmud.LandReturnedForTheExcess
open Catalog

def paragraph6 : List String := ["תנא", "אם", "היה", "סמוך", "לשדהו", "אפי'", "כל", "שהוא", "מחזיר", "לו", "קרקע"]
def paragraph7 : List String := ["בעי", "רב", "אשי", "בור", "מהו", "שתפסיק", "אמת", "המים", "מהו", "שתפסיק", "דרך", "הרבים", "מהו", "שתפסיק", "ריכבא", "דדיקלא", "מהו", "שתפסיק", "תיקו:"]
def paragraph8 : List String := ["ולא", "את", "הרובע", "בלבד", "מחזיר", "לו", "אלא", "כל", "המותר:", "כלפי", "לייא", "תאני", "רבין", "בר", "רב", "נחמן", "לא", "את", "המותר", "בלבד", "מחזיר", "לו", "אלא", "את", "כל", "הרבעין", "כולן:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev landBack (adjacent : Bool) (excessKav : Nat) : Bool := adjacent || decide (excessKav ≥ 9)
abbrev returned (ravinReading : Bool) (quarters excess : Nat) : Nat := if ravinReading then quarters + excess else excess

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 13).take 1 = ["אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 4 = ["אם", "היה", "סמוך", "לשדהו"]) ∧
    (landBack true 1 = true ∧ landBack false 1 = false ∧ landBack false 9 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 46).take 10 = ["לא", "את", "המותר", "בלבד", "מחזיר", "לו", "אלא", "את", "כל", "הרבעין"]) ∧
    (returned true 4 2 = 6 ∧ returned false 4 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandReturnedForTheExcess
