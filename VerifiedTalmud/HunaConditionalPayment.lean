import VerifiedTalmud.Catalog
/-! 74a:13–15. Compare the retrospective status at an observation date, assuming the condition is ultimately fulfilled exactly when eventuallyPaid holds. Once payment has occurred, observing final effectiveness alone cannot settle the dispute about timing. -/
namespace Talmud.HunaConditionalPayment
open Catalog

def paragraph13 : List String := ["וצריכא", "דאי", "אשמעינן", "גבי", "קידושין", "בהא", "קאמר", "רב", "הונא", "והוא", "יתן", "משום", "דלקרובה", "קאתי", "אבל", "גבי", "גירושין", "דלרחוקה", "קאתי", "אימא", "מודה", "ליה", "לרב", "יהודה"]
def paragraph14 : List String := ["ואי", "אשמעינן", "גבי", "גירושין", "בהא", "קאמר", "רב", "הונא", "והיא", "תתן", "משום", "דלא", "כסיף", "למיתבעה", "אבל", "גבי", "קידושין", "דכסיפא", "למיתבעיה", "אימא", "מודי", "ליה", "לרב", "יהודה"]
def paragraph15 : List String := ["ואי", "אשמעינן", "גבי", "קידושין", "בהא", "קאמר", "רב", "יהודה", "לכשיתן", "משום", "דכסיפא", "למיתבעיה", "אבל", "גבי", "גירושין", "דלא", "כסיף", "למיתבעה", "אימא", "מודה", "ליה", "לרב", "הונא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev earlyEffect (eventuallyPaid : Bool) := eventuallyPaid
abbrev deferredEffect (eventuallyPaid paidAlready : Bool) := eventuallyPaid && paidAlready

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 1 = ["הונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 23).take 1 = ["יהודה"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 4 = ["רב", "הונא", "והוא", "יתן"] ∧
     (words.drop 54).take 3 = ["רב", "יהודה", "לכשיתן"]) ∧
    (earlyEffect p ≠ deferredEffect p a ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 30).take 4 = ["רב", "הונא", "והיא", "תתן"] ∧
     (words.drop 35).take 3 = ["דלא", "כסיף", "למיתבעה"]) ∧
    (earlyEffect p = deferredEffect p true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HunaConditionalPayment
