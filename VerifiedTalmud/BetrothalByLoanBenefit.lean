import VerifiedTalmud.Catalog
/-! 6b:7–8. A true flag marks betrothal with the benefit of a loan, a false one betrothal with the loan itself. Four are lent and five are to be repaid. -/
namespace Talmud.BetrothalByLoanBenefit
open Catalog

def paragraph7 : List String := ["אמר", "אביי", "המקדש", "במלוה", "אינה", "מקודשת", "בהנאת", "מלוה", "מקודשת", "ואסור", "לעשות", "כן", "מפני", "הערמת", "רבית"]
def paragraph8 : List String := ["האי", "הנאת", "מלוה", "ה\"ד", "אילימא", "דאזקפה", "דאמר", "לה", "ארבע", "בחמשה", "הא", "רבית", "מעלייתא", "הוא", "ועוד", "היינו", "מלוה"]

def words : List String := paragraph7 ++ paragraph8
abbrev betrothed (byBenefitOfLoan : Bool) := byBenefitOfLoan

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["המקדש", "במלוה", "אינה", "מקודשת", "בהנאת", "מלוה", "מקודשת"]) ∧
    (betrothed b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (lent repaid : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 4 = ["דאמר", "לה", "ארבע", "בחמשה"]) ∧
    (lent = 4 → repaid = 5 → repaid - lent = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BetrothalByLoanBenefit
