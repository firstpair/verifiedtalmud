import VerifiedTalmud.Catalog
/-! 18b:6–7. Let s and g count the sin offerings and provisional guilt offerings for the same acts. Assume the rule that the two are divided alike, as Abaye argues. This is the same rule read in the other direction, for the position Abaye rejects. -/
namespace Talmud.DividedOfferingsRule
open Catalog

def paragraph6 : List String := ["א\"ל", "אביי", "ואת", "לא", "תסברא", "דידיעות", "ספק", "מחלקות", "לחטאות", "דאי", "סלקא", "דעתך", "ידיעות", "אין", "מחלקות", "לחטאות", "וחטאת", "אחת", "מביא", "אמאי", "מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת"]
def paragraph7 : List String := ["והתניא", "כללו", "של", "דבר", "כל", "שחלוקין", "בחטאות", "חלוקין", "באשמות"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (g s : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 19).take 8 = ["אמאי", "מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת"]) ∧
    (g = s → 1 < g → 1 < s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g s : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 5 = ["כל", "שחלוקין", "בחטאות", "חלוקין", "באשמות"]) ∧
    (g = s → s = 1 → g = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DividedOfferingsRule
