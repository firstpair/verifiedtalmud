import VerifiedTalmud.Catalog
/-! 105b:14. Hold locust or wind damage fixed. The first view tests whether the disaster was regional. Apply the stated exception to rent fixed in money and preserve the first rule otherwise. -/
namespace Talmud.RegionalLossUnderMoneyRent
open Catalog

def words : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "ואכלה", "חגב", "או", "נשדפה", "אם", "מכת", "מדינה", "היא", "מנכה", "לו", "מן", "חכורו", "אם", "אינה", "מכת", "מדינה", "אין", "מנכה", "לו", "מן", "חכורו", "ר'", "יהודה", "אומר", "אם", "קיבלה", "הימנו", "במעות", "בין", "כך", "ובין", "כך", "אינו", "מנכה", "לו", "מחכורו:"]

abbrev deduct (yehuda regional cash : Bool) := regional && !(yehuda && cash)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 25).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["ואכלה", "חגב", "או", "נשדפה"] ∧
     (words.drop 8).take 8 = ["אם", "מכת", "מדינה", "היא", "מנכה", "לו", "מן", "חכורו"] ∧
     (words.drop 16).take 9 = ["אם", "אינה", "מכת", "מדינה", "אין", "מנכה", "לו", "מן", "חכורו"]) ∧
    (deduct false r c = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 15 = ["ר'", "יהודה", "אומר", "אם", "קיבלה", "הימנו", "במעות", "בין", "כך", "ובין", "כך", "אינו", "מנכה", "לו", "מחכורו:"]) ∧
    (deduct true r c ≠ deduct false r c ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.RegionalLossUnderMoneyRent
