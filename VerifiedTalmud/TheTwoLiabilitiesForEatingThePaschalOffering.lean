import VerifiedTalmud.Catalog
/-! 41b:15–17. Assume the stated quantity and restrict preparation to fully or partially roasted meat. Each flag marks one of the two examples. No conclusion about unlisted cases is implied. Both cases are described as liable. Holding the explicit text to partially roasted meat leaves the daytime fully roasted example without that particular ground. -/
namespace Talmud.TheTwoLiabilitiesForEatingThePaschalOffering
open Catalog

def paragraph15 : List String := ["תנו", "רבנן", "אכל", "צלי", "מבעוד", "יום", "חייב", "וכזית", "נא", "משחשיכה", "חייב"]
def paragraph16 : List String := ["קתני", "צלי", "דומיא", "דנא", "מה", "נא", "בלאו", "אף", "צלי", "בלאו"]
def paragraph17 : List String := ["בשלמא", "נא", "כתיב", "אל", "תאכלו", "ממנו", "נא", "אלא", "צלי", "מנלן"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev cases1425 (night complete : Bool) := (complete && !night, !complete && night)

theorem textualCase (n c : Bool) :
    ((words.drop 2).take 9 = ["אכל", "צלי", "מבעוד", "יום", "חייב", "וכזית", "נא", "משחשיכה", "חייב"]) ∧
    (cases1425 n c ≠ (false,false) ↔ n ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem consequence  :
    ((words.drop 15).take 6 = ["מה", "נא", "בלאו", "אף", "צלי", "בלאו"] ∧
     (words.drop 21).take 10 = ["בשלמא", "נא", "כתיב", "אל", "תאכלו", "ממנו", "נא", "אלא", "צלי", "מנלן"]) ∧
    ((cases1425 false true).1 = true ∧ (cases1425 false true).2 = false ∧ (cases1425 true false).2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoLiabilitiesForEatingThePaschalOffering
