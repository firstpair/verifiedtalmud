import VerifiedTalmud.Catalog
/-! 75b:2–3. A gift sent “so that you will lend to me” before a loan, or “for your money that was idle” after repaying, is interest. The flags mark a benefit and its tie to the loan. Rabban Gamliel of the mishna is taken to be Rabban Gamliel of Yavne. Words too can be interest, such as telling the lender news useful to him. Rabbi Shimon of the mishna (ר"ש) is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.InterestBeforeAndInterestInWords
open Catalog

def paragraph2 : List String := ["רבן", "גמליאל", "אומר", "יש", "רבית", "מוקדמת", "ויש", "רבית", "מאוחרת", "כיצד", "נתן", "עיניו", "ללוות", "הימנו", "והוא", "משלח", "לו", "ואומר", "בשביל", "שתלוני", "זו", "היא", "רבית", "מוקדמת", "לוה", "הימנו", "והחזיר", "לו", "את", "מעותיו", "והוא", "משלח", "לו", "ואומר", "בשביל", "מעותיך", "שהיו", "בטילות", "אצלי", "זו", "היא", "רבית", "מאוחרת"]
def paragraph3 : List String := ["ר\"ש", "אומר", "יש", "רבית", "דברים", "לא", "יאמר", "לו", "דע", "כי", "בא", "איש", "פלוני", "ממקום", "פלוני"]

def words : List String := paragraph2 ++ paragraph3
abbrev isInterest (benefit tiedToLoan : Bool) : Bool := benefit && tiedToLoan

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 2 = ["רבן", "גמליאל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 43).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 4 = ["זו", "היא", "רבית", "מוקדמת"]) ∧
    (isInterest true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 3 = ["יש", "רבית", "דברים"]) ∧
    (isInterest b false = false ∧ isInterest true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.InterestBeforeAndInterestInWords
