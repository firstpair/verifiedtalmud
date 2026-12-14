import VerifiedTalmud.Catalog
/-! 115a:2. The first flag says he needed money, the second that a rumor of theft from him spread in the city. Without the rumor, need for money would explain the sale. The first flag says he does not usually sell his belongings, the second that a rumor of theft from him spread in the city. Both together support his claim. -/
namespace Talmud.ReputationOfTheftInTheCity
open Catalog

def words : List String := ["ודלמא", "איצטריך", "ליה", "זוזי", "וזבין", "אמר", "רב", "אשי", "הרי", "יצא", "לו", "שם", "גניבה", "בעיר:"]

abbrev mightHaveSold (neededMoney theftRumored : Bool) := neededMoney && !theftRumored
abbrev ownerBelieved (doesNotSell theftRumored : Bool) := doesNotSell && theftRumored

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 5).take 5 = ["אמר", "רב", "אשי", "הרי", "יצא"]) else
  false

theorem textualCase (n r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["ודלמא", "איצטריך", "ליה", "זוזי", "וזבין"]) ∧
    (mightHaveSold n r = true ↔ n = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 5 = ["הרי", "יצא", "לו", "שם", "גניבה"]) ∧
    (ownerBelieved d r = true ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.ReputationOfTheftInTheCity
