import VerifiedTalmud.Catalog
/-! 20b:12–15. If one man borrowed from three, they are returned to the borrower, since three lenders would not keep their documents together. The first flag is a single borrower; the second a single lender. Rabban Shimon ben Gamliel of the mishna is taken to be the second of that name, father of Rabbi Yehuda HaNasi. They are returned to the lender, who keeps his documents together. -/
namespace Talmud.OneBorrowerThreeLenders
open Catalog

def paragraph12 : List String := ["רשב\"ג", "אומר", "אחד", "הלוה", "משלשה", "יחזיר", "ללוה", "וכו':", "דאי", "ס\"ד", "דמלוין", "נינהו", "מאי", "בעו", "גבי", "הדדי"]
def paragraph13 : List String := ["דלמא", "לקיומינהו", "אזלי", "דמקיימי"]
def paragraph14 : List String := ["דלמא", "מידא", "דספרא", "נפיל", "לא", "משהי", "איניש", "קיומיה", "בידא", "דספרא:"]
def paragraph15 : List String := ["שלשה", "שלוו", "מאחד", "יחזיר", "למלוה", "וכו':", "דאי", "ס\"ד", "דלוין", "נינהו", "מאי", "בעו", "גבי", "הדדי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev returnToBorrower (sameBorrower sameLender : Bool) := sameBorrower && !sameLender

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 5 = ["אחד", "הלוה", "משלשה", "יחזיר", "ללוה"]) ∧
    (returnToBorrower true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 5 = ["שלשה", "שלוו", "מאחד", "יחזיר", "למלוה"]) ∧
    (returnToBorrower b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OneBorrowerThreeLenders
