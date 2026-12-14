import VerifiedTalmud.Catalog
/-! 3a:2–3. For the initial reading discussed and set aside, require whole units. Two rounded-down halves exhaust exactly the even awards. Assume an even positive award and impose the two-witness prerequisite on each payment. The pair pays the full amount exactly when the threshold is met. -/
namespace Talmud.RavWitnessPaymentPair
open Catalog

def paragraph2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עד", "זומם", "משלם", "לפי", "חלקו", "מאי", "משלם", "לפי", "חלקו", "אילמא", "דהאי", "משלם", "פלגא", "והאי", "משלם", "פלגא", "תנינא", "משלשין", "בממון", "ואין", "משלשין", "במלקות"]
def paragraph3 : List String := ["אלא", "כגון", "דאיתזום", "חד", "מינייהו", "דמשלם", "פלגא", "דידיה", "ומי", "משלם", "והא", "תניא", "אין", "עד", "זומם", "משלם", "ממון", "עד", "שיזומו", "שניהם"]

def words : List String := paragraph2 ++ paragraph3
def halfPayment (total : Nat) := total / 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "יהודה", "אמר", "רב", "עד", "זומם", "משלם", "לפי", "חלקו"] ∧
     (words.drop 15).take 6 = ["דהאי", "משלם", "פלגא", "והאי", "משלם", "פלגא"]) ∧
    (halfPayment t + halfPayment t = t ↔ t % 2 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold halfPayment
  omega

theorem consequence (n count : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 8 = ["אין", "עד", "זומם", "משלם", "ממון", "עד", "שיזומו", "שניהם"]) ∧
    (0 < n → ((if 2 ≤ count then 2*halfPayment (2*n) else 0) = 2*n ↔ 2 ≤ count)) := by
  refine ⟨by decide, ?_⟩
  unfold halfPayment
  split <;> omega

end Talmud.RavWitnessPaymentPair
