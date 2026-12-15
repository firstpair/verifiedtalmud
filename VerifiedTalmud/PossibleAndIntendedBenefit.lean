import VerifiedTalmud.Catalog
/-! 25b:10–11. The first flag marks that the benefit could be avoided, the second that he intends it. Where it cannot be avoided and he does not intend it, all permit it. They are the Tannaim Rabbi Yehuda (bar Ilai) and Rabbi Shimon (bar Yoḥai). Following Rabbi Yehuda, Abaye permits whenever avoidance is impossible, even with intent, and forbids whenever it is possible. -/
namespace Talmud.PossibleAndIntendedBenefit
open Catalog

def paragraph10 : List String := ["איכא", "דאמרי", "אפשר", "ולא", "מיכוין", "היינו", "פלוגתייהו", "דר'", "יהודה", "ור'", "שמעון", "לא", "אפשר", "ולא", "קא", "מיכוין", "כולי", "עלמא", "לא", "פליגי", "דשרי", "כי", "פליגי", "דלא", "אפשר", "וקא", "מיכוין", "ואליבא", "דר'", "שמעון", "דאזיל", "בתר", "כוונה", "כולי", "עלמא", "לא", "פליגי", "דאסור", "כי", "פליגי", "אליבא", "דר'", "יהודה", "דאמר", "לא", "שנא", "מתכוין", "ולא", "שנא", "שאין", "מתכוין", "אפשר", "אסור"]
def paragraph11 : List String := ["אביי", "כרבי", "יהודה"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (possibleToAvoid intends : Bool) : Bool := !possibleToAvoid && !intends
abbrev abayeRules (possibleToAvoid intends : Bool) : Bool := !possibleToAvoid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["ור'", "שמעון"]) else
  if p = «abaye» then decide ((words.drop 53).take 1 = ["אביי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 10 = ["לא", "אפשר", "ולא", "קא", "מיכוין", "כולי", "עלמא", "לא", "פליגי", "דשרי"]) ∧
    (permitted false false = true ∧ permitted true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 53).take 3 = ["אביי", "כרבי", "יהודה"]) ∧
    (abayeRules false i = true ∧ abayeRules true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PossibleAndIntendedBenefit
