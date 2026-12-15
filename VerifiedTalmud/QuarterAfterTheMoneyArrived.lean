import VerifiedTalmud.Catalog
/-! 58b:16. Rav Ashi explains the baraita’s quarter. A quarter of one hundred is twenty-five. The first flag says the money reached the prior owner, the second that it is counted from the price. The quarter is reckoned after the money came into his possession. -/
namespace Talmud.QuarterAfterTheMoneyArrived
open Catalog

def words : List String := ["אמר", "רב", "אשי", "כי", "תניא", "ההיא", "לאחר", "שבאו", "מעות", "לידו", "אמר", "רב"]

abbrev quarterOf (amount : Nat) : Nat := amount / 4
abbrev counted (afterReceipt fromPrice : Bool) : Bool := afterReceipt && fromPrice

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["אמר", "רב", "אשי", "כי", "תניא", "ההיא"]) ∧
    (quarterOf 100 = 25 ∧ quarterOf 40 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["לאחר", "שבאו", "מעות", "לידו"]) ∧
    (counted true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.QuarterAfterTheMoneyArrived
