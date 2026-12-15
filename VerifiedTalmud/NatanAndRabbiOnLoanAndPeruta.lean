import VerifiedTalmud.Catalog
/-! 48b:6. They differ over a wage: whether the obligation accrues throughout or only at the end. The first flag is the first tanna’s side; the second Rabbi Natan’s side. A loan plus a peruta: one holds her mind is on the loan, so she is not betrothed; the other that it is on the peruta. The first flag is that her mind is on the peruta; the second that only a loan is given. -/
namespace Talmud.NatanAndRabbiOnLoanAndPeruta
open Catalog

def words : List String := ["בין", "ת\"ק", "לרבי", "נתן", "איכא", "בינייהו", "שכירות", "בין", "רבי", "נתן", "לר'", "יהודה", "הנשיא", "איכא", "בינייהו", "מלוה", "ופרוטה", "מר", "סבר", "מלוה", "ופרוטה", "דעתיה", "אמלוה", "ומר", "סבר", "דעתיה", "אפרוטה"]

abbrev betrothed (mindOnPeruta loanOnly : Bool) : Bool := mindOnPeruta || !loanOnly
abbrev wageDispute (firstTanna natan : Bool) : Bool := firstTanna != natan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 2).take 2 = ["לרבי", "נתן"]) else
  if p = «rabi» then decide ((words.drop 10).take 3 = ["לר'", "יהודה", "הנשיא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 7 = ["בין", "ת\"ק", "לרבי", "נתן", "איכא", "בינייהו", "שכירות"]) ∧
    (wageDispute true false = true ∧ wageDispute b b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 17).take 6 = ["מר", "סבר", "מלוה", "ופרוטה", "דעתיה", "אמלוה"]) ∧
    (betrothed true l = true ∧ betrothed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NatanAndRabbiOnLoanAndPeruta
