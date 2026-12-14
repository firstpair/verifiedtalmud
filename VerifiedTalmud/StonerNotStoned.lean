import VerifiedTalmud.Catalog
/-! 2b:1–2. Let the penalties be numbers with zero for none. The inference assumes the lesser act receives no more than the greater. A true flag marks conspiring witnesses, whom the verse excludes. -/
namespace Talmud.StonerNotStoned
open Catalog

def paragraph1 : List String := ["ומה", "הסוקל", "אינו", "נסקל", "הבא", "לסקול", "ולא", "סקל", "אינו", "דין", "שלא", "יסקל", "אלא", "מחוורתא", "כדשנינן", "מעיקרא:"]
def paragraph2 : List String := ["מעידין", "אנו", "באיש", "פלוני", "שהוא", "חייב", "גלות", "כו':", "מנא", "הני", "מילי", "אמר", "ר\"ל", "דאמר", "קרא", "(דברים", "יט,", "ה)", "הוא", "ינוס", "אל", "אחת", "הערים", "הוא", "ולא", "זוממין"]

def words : List String := paragraph1 ++ paragraph2
abbrev exiled (conspirator : Bool) := !conspirator

theorem textualCase (p1 p2 : Nat) :
    ((words.drop 0).take 12 = ["ומה", "הסוקל", "אינו", "נסקל", "הבא", "לסקול", "ולא", "סקל", "אינו", "דין", "שלא", "יסקל"]) ∧
    (p1 = 0 → p2 ≤ p1 → p2 = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    ((words.drop 39).take 3 = ["הוא", "ולא", "זוממין"]) ∧
    (exiled c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StonerNotStoned
