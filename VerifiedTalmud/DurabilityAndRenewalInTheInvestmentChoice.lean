import VerifiedTalmud.Catalog
/-! 79a:12–13. Use ordinal ranks from the four successive preferences. Equal ranks identify the same asset. Keep the general criterion separate from disagreement about whether particular resources regenerate. -/
namespace Talmud.DurabilityAndRenewalInTheInvestmentChoice
open Catalog

def paragraph12 : List String := ["גמ׳", "פשיטא", "ארעא", "ובתי", "ארעא", "בתי", "ודיקלי", "בתי", "דיקלי", "ואילני", "דיקלי", "אילני", "וגופני", "אילני"]
def paragraph13 : List String := ["אבא", "זרדתא", "ופירא", "דכוורי", "אמרי", "לה", "פירא", "ואמרי", "לה", "קרנא", "כללא", "דמילתא", "גזעו", "מחליף", "פירא", "אין", "גזעו", "מחליף", "קרנא"]

def words : List String := paragraph12 ++ paragraph13
inductive Asset59 where | land | house | palm | tree | vine deriving DecidableEq
open Asset59
def rank59 : Asset59 → Nat | land => 4 | house => 3 | palm => 2 | tree => 1 | vine => 0
abbrev choose59 (x y : Asset59) := if rank59 x ≥ rank59 y then x else y
abbrev principal59 (renews : Bool) := !renews

theorem textualCase (x y z : Asset59) :
    ((words.drop 2).take 12 = ["ארעא", "ובתי", "ארעא", "בתי", "ודיקלי", "בתי", "דיקלי", "ואילני", "דיקלי", "אילני", "וגופני", "אילני"]) ∧
    (choose59 (choose59 x y) z = choose59 x (choose59 y z)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases z <;> decide

theorem consequence (r : Bool) :
    ((words.drop 26).take 7 = ["גזעו", "מחליף", "פירא", "אין", "גזעו", "מחליף", "קרנא"]) ∧
    (principal59 r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DurabilityAndRenewalInTheInvestmentChoice
