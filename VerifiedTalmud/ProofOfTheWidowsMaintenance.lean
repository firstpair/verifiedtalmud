import VerifiedTalmud.Catalog
/-! 96a:16. Rabbi Yohanan contrasts the heirs’ assertion of payment with the widow’s denial. Compare one installment. The two alternatives place proof of payment on the heirs or proof of nonreceipt on the widow. The dilemma does not decide between them. -/
namespace Talmud.ProofOfTheWidowsMaintenance
open Catalog

def words : List String := ["בעי", "ר'", "יוחנן", "יתומים", "אומרים", "נתננו", "והיא", "אומרת", "לא", "נטלתי", "על", "מי", "להביא", "ראיה"]

abbrev matches668 (paid : Bool) := (paid,!paid)
abbrev burden668 (orphans : Bool) (paid : Bool) := if orphans then paid else !paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["יתומים", "אומרים", "נתננו", "והיא", "אומרת", "לא", "נטלתי"]) ∧
    ((matches668 p).1 ≠ (matches668 p).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["על", "מי", "להביא", "ראיה"]) ∧
    (burden668 true p = true ↔ burden668 false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProofOfTheWidowsMaintenance
