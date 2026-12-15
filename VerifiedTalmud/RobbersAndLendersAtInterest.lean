import VerifiedTalmud.Catalog
/-! 27a:11–13. The first flag marks a robber, the second a lender at interest; either is disqualified. This refutes Abaye. Robbers and those who betray oaths, which the Gemara reads as monetary oaths; a robber is disqualified whatever else is true. -/
namespace Talmud.RobbersAndLendersAtInterest
open Catalog

def paragraph11 : List String := ["מיתיבי", "אל", "תשת", "רשע", "עד", "אל", "תשת", "חמס", "עד", "אלו", "גזלנין", "ומועלין", "בשבועות", "מאי", "לאו", "אחד", "שבועת", "שוא", "ואחד", "שבועת", "ממון"]
def paragraph12 : List String := ["לא", "אידי", "ואידי", "שבועת", "ממון", "ומאי", "שבועות", "שבועות", "דעלמא"]
def paragraph13 : List String := ["מיתיבי", "אל", "תשת", "רשע", "עד", "אל", "תשת", "חמס", "עד", "אלו", "גזלנין", "ומלוי", "רביות", "תיובתא", "דאביי", "תיובתא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev disqualified (robber lender : Bool) : Bool := robber || lender

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 43).take 2 = ["תיובתא", "דאביי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 39).take 4 = ["אלו", "גזלנין", "ומלוי", "רביות"]) ∧
    (disqualified false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 4 = ["אלו", "גזלנין", "ומועלין", "בשבועות"]) ∧
    (disqualified true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RobbersAndLendersAtInterest
