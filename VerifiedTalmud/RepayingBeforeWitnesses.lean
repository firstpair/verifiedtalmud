import VerifiedTalmud.Catalog
/-! 41b:1–2. The first flag marks a loan given before witnesses, the second that the lender trusted the borrower. A loan without witnesses need not be repaid before witnesses. He meant a loan given before witnesses, which shows the lender did not trust him; where the lender trusted him, no witnesses are needed. -/
namespace Talmud.RepayingBeforeWitnesses
open Catalog

def paragraph1 : List String := ["תיובתא", "דרב", "אסי"]
def paragraph2 : List String := ["אמר", "לך", "רב", "אסי", "אנא", "כי", "אמרי", "היכא", "דמעיקרא", "אוזפיה", "בעדים", "דלא", "לדידיה", "הימניה", "הכא", "הא", "הימניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustRepayWithWitnesses (lentWithWitnesses trusted : Bool) : Bool := lentWithWitnesses && !trusted

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 5).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 0).take 3 = ["תיובתא", "דרב", "אסי"]) ∧
    (mustRepayWithWitnesses false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 11).take 3 = ["דמעיקרא", "אוזפיה", "בעדים"]) ∧
    (mustRepayWithWitnesses true false = true ∧ mustRepayWithWitnesses w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RepayingBeforeWitnesses
