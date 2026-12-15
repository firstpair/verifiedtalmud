import VerifiedTalmud.Catalog
/-! 21a:12–13. The first flag marks the extra word “and he sends her”, the second the words “her hand”. Abaye derives agency from the first, so it holds whatever “her hand” teaches. Abaye is the Amora. The first flag marks a minor daughter, the second that it is against her will. A father receives a bill of divorce for his minor daughter even against her will. -/
namespace Talmud.AgencyFromTheWordSend
open Catalog

def paragraph12 : List String := ["ואביי", "אטו", "שליחו'", "מידה", "איתרבי", "מושלח", "(דברים", "כד,", "א)", "ושלחה", "איתרבי"]
def paragraph13 : List String := ["ואב\"א", "שליחות", "לקבלה", "נמי", "אשכחן", "בעל", "כורחה", "שכן", "אב", "מקבל", "גט", "לבתו", "קטנה", "בעל", "כורחה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev agencyValid (sendWord handWord : Bool) : Bool := sendWord || handWord
abbrev fatherReceives (minor againstWill : Bool) : Bool := minor || !againstWill

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 4 = ["אטו", "שליחו'", "מידה", "איתרבי"]) ∧
    (agencyValid true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 18).take 6 = ["שכן", "אב", "מקבל", "גט", "לבתו", "קטנה"]) ∧
    (fatherReceives true w = true ∧ fatherReceives false w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AgencyFromTheWordSend
