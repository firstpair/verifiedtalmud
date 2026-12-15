import VerifiedTalmud.Catalog
/-! 63a:6–7. The first flag marks the refusal, the second that the court would first wait to advise him. He must divorce her and pay the marriage contract at once. The first flag marks a betrothed woman, the second a married one. The rule is the same for both. -/
namespace Talmud.IWillNotSustainHer
open Catalog

def paragraph6 : List String := ["והאמר", "רב", "האומר", "איני", "זן", "ואיני", "מפרנס", "יוציא", "ויתן", "כתובה", "ולאו", "לאמלוכי", "ביה", "בעי:"]
def paragraph7 : List String := ["מיתבי", "אחת", "לי", "ארוסה", "ונשואה", "ואפי'", "נדה", "ואפילו", "חולה", "ואפי'", "שומרת", "יבם"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustDivorce (refusesSupport waitForAdvice : Bool) : Bool := refusesSupport && !waitForAdvice
abbrev rebelliousRule (betrothed married : Bool) : Bool := betrothed || married

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "האומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 8 = ["האומר", "איני", "זן", "ואיני", "מפרנס", "יוציא", "ויתן", "כתובה"]) ∧
    (mustDivorce true false = true ∧ mustDivorce false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b m : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 4 = ["אחת", "לי", "ארוסה", "ונשואה"]) ∧
    (rebelliousRule true m = true ∧ rebelliousRule b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

end Talmud.IWillNotSustainHer
