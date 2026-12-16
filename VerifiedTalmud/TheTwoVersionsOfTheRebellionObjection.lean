import VerifiedTalmud.Catalog
/-! 63a:8–9. The first version accepts the labor interpretation without difficulty. It questions the significance of refusal during an existing temporary restriction. The alternative opening finds the marital interpretation straightforward in the illness case. This identifies the starting point of each argument without deciding the dispute. -/
namespace Talmud.TheTwoVersionsOfTheRebellionObjection
open Catalog

def paragraph8 : List String := ["(בשלמא", "למאן", "דאמר", "ממלאכה", "שפיר", "אלא", "למאן", "דאמר", "מתשמיש", "נדה", "בת", "תשמיש", "היא", "אמר", "לך", "אינו", "דומה", "מי", "שיש", "לו", "פת", "בסלו", "למי", "שאין", "לו"]
def paragraph9 : List String := ["איכא", "דאמרי)", "בשלמא", "למאן", "דאמר", "מתשמיש", "היינו", "דקתני", "חולה"]

def words : List String := paragraph8 ++ paragraph9
inductive Reading173 where | labor | relations deriving DecidableEq
open Reading173
abbrev straightforward173 (illnessVersion : Bool) := if illnessVersion then relations else labor

theorem textualCase  :
    ((words.drop 1).take 4 = ["למאן", "דאמר", "ממלאכה", "שפיר"] ∧
     (words.drop 6).take 7 = ["למאן", "דאמר", "מתשמיש", "נדה", "בת", "תשמיש", "היא"]) ∧
    (straightforward173 false = labor ∧ straightforward173 false ≠ relations) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 25).take 9 = ["איכא", "דאמרי)", "בשלמא", "למאן", "דאמר", "מתשמיש", "היינו", "דקתני", "חולה"]) ∧
    (straightforward173 v ≠ straightforward173 (!v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheTwoVersionsOfTheRebellionObjection
