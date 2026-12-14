import VerifiedTalmud.Catalog
/-! 114b:10. The first flag marks that the debtor is alive, the second collateral taken at the time of the loan. After the debtor’s death the creditor may take it from the children. The Torah commands its return, as Rabbi Meir’s question assumes; collateral taken at the time of the loan need not be returned. -/
namespace Talmud.CollateralAfterTheDebtorDied
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "משכנו", "ומת", "שומטו", "מעל", "גבי", "בניו", "מיתיבי", "אמר", "ר'", "מאיר", "וכי", "מאחר", "שממשכנין", "למה", "מחזירין", "למה", "מחזירין", "רחמנא", "אמר", "אהדר", "אלא", "מאחר", "שמחזירין"]

abbrev mustReturn (debtorAlive takenAtLoan : Bool) : Bool := debtorAlive && !takenAtLoan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["שומטו", "מעל", "גבי", "בניו"]) ∧
    (mustReturn false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 3 = ["רחמנא", "אמר", "אהדר"]) ∧
    (mustReturn true false = true ∧ mustReturn true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollateralAfterTheDebtorDied
