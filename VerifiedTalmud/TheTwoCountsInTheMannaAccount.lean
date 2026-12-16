import VerifiedTalmud.Catalog
/-! 75a:12–13. In the account one extra portion goes to the first household in the nine-month case and to the second in the seven-month case. The total adds one under either assignment. Only its distribution distinguishes the two accounts. -/
namespace Talmud.TheTwoCountsInTheMannaAccount
open Catalog

def paragraph12 : List String := ["אחרים", "אומרים", "גד", "שדומה", "להגדה", "שמושכת", "לבו", "של", "אדם", "כמים", "תניא", "אידך", "גד", "שמגיד", "להם", "לישראל", "אי", "בן", "תשעה", "לראשון", "ואי", "בן", "שבעה", "לאחרון"]
def paragraph13 : List String := ["לבן", "שמלבין", "עונותיהן", "של", "ישראל"]

def words : List String := paragraph12 ++ paragraph13
abbrev portions328 (first : Bool) (a b : Nat) := if first then (a+1,b) else (a,b+1)

theorem textualCase (a b : Nat) :
    ((words.drop 12).take 12 = ["גד", "שמגיד", "להם", "לישראל", "אי", "בן", "תשעה", "לראשון", "ואי", "בן", "שבעה", "לאחרון"]) ∧
    (portions328 true a b ≠ portions328 false a b) := by
  refine ⟨by decide, ?_⟩
  simp [portions328]

theorem consequence (a b : Nat) :
    ((words.drop 16).take 8 = ["אי", "בן", "תשעה", "לראשון", "ואי", "בן", "שבעה", "לאחרון"]) ∧
    ((a+1)+b = a+(b+1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheTwoCountsInTheMannaAccount
