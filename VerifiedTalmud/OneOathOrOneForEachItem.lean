import VerifiedTalmud.Catalog
/-! 33a:3–4. A general denial, “we know no testimony for you,” is one oath however many items the claim names. A denial that names the deposit, loan, theft and lost item is an oath for each. With the four items of the mishna that is three oaths more than a general denial. -/
namespace Talmud.OneOathOrOneForEachItem
open Catalog

def paragraph3 : List String := ["מתני׳", "משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידוני", "שיש", "לי", "ביד", "פלוני", "פקדון", "ותשומת", "יד", "וגזל", "ואבידה", "שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "אין", "חייבין", "אלא", "אחת"]
def paragraph4 : List String := ["שבועה", "שאין", "אנו", "יודעין", "שיש", "לך", "ביד", "פלוני", "פקדון", "ותשומת", "יד", "וגזל", "ואבידה", "חייבין", "על", "כל", "אחת", "ואחת"]

def words : List String := paragraph3 ++ paragraph4
abbrev oathsOwed (perItem : Bool) (items : Nat) : Nat := if perItem then items else 1

theorem textualCase (n : Nat) :
    ((words.drop 17).take 10 = ["שבועה", "שאין", "אנו", "יודעין", "לך", "עדות", "אין", "חייבין", "אלא", "אחת"]) ∧
    (oathsOwed false n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [oathsOwed]

theorem consequence (n : Nat) :
    ((words.drop 28).take 7 = ["שאין", "אנו", "יודעין", "שיש", "לך", "ביד", "פלוני"]) ∧
    (oathsOwed true n = n ∧ oathsOwed true 4 - oathsOwed false 4 = 3) := by
  refine ⟨by decide, ?_⟩
  simp [oathsOwed]

end Talmud.OneOathOrOneForEachItem
