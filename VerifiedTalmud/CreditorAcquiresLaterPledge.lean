import VerifiedTalmud.Catalog
/-! 82a:7–8. From “it shall be righteousness for you”: returning it is righteousness only if he owns it; the flag marks that he took a pledge. One taken later, not at the time of the loan; a pledge taken at the time of the loan is not acquired this way. -/
namespace Talmud.CreditorAcquiresLaterPledge
open Catalog

def paragraph7 : List String := ["דאמר", "ר'", "יצחק", "מנין", "לבעל", "חוב", "שקונה", "משכון", "שנאמר", "(דברים", "כד,", "יג)", "ולך", "תהיה", "צדקה", "אם", "אינו", "קונה", "משכון", "צדקה", "מנא", "ליה", "מכאן", "לבעל", "חוב", "שקונה", "משכון"]
def paragraph8 : List String := ["ותסברא", "אימור", "דאמר", "ר'", "יצחק", "במשכנו", "שלא", "בשעת", "הלואתו", "אבל", "משכנו", "בשעת", "הלואתו", "מי", "אמר"]

def words : List String := paragraph7 ++ paragraph8
abbrev acquires (taken atLoan : Bool) : Bool := taken && !atLoan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 3 = ["ר'", "יצחק", "מנין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 12).take 3 = ["ולך", "תהיה", "צדקה"]) ∧
    (acquires t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 32).take 4 = ["במשכנו", "שלא", "בשעת", "הלואתו"]) ∧
    (acquires t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CreditorAcquiresLaterPledge
