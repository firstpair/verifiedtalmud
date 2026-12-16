import VerifiedTalmud.Catalog
/-! 42a:12–13. Fix a claim founded on a minor’s own delivery. The verse about an adult delivering property blocks an oath on that basis. Treat both clauses as referring to one oath. Applying both predicates to the same case yields the contradiction raised here. The model leaves the resolution open. -/
namespace Talmud.TheMinorAsClaimantAndRecipient
open Catalog

def paragraph12 : List String := ["אין", "נשבעין", "על", "טענת", "חרש", "שוטה", "וקטן", "ואין", "משביעין", "את", "הקטן:", "מ\"ט", "אמר", "קרא", "(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כסף", "או", "כלים", "לשמור", "ואין", "נתינת", "קטן", "כלום:"]
def paragraph13 : List String := ["אבל", "נשבעין", "לקטן", "ולהקדש:", "והא", "אמרת", "רישא", "אין", "נשבעין", "על", "טענת", "שוטה", "וקטן"]

def words : List String := paragraph12 ++ paragraph13
abbrev opening273 (minorClaim oath : Bool) := minorClaim = true → oath = false
abbrev later273 (minorRecipient oath : Bool) := minorRecipient = true → oath = true

theorem textualCase (o : Bool) :
    ((words.drop 0).take 7 = ["אין", "נשבעין", "על", "טענת", "חרש", "שוטה", "וקטן"] ∧
     (words.drop 26).take 4 = ["ואין", "נתינת", "קטן", "כלום:"]) ∧
    (opening273 true o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 30).take 4 = ["אבל", "נשבעין", "לקטן", "ולהקדש:"] ∧
     (words.drop 34).take 3 = ["והא", "אמרת", "רישא"]) ∧
    (¬ (opening273 true o ∧ later273 true o)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheMinorAsClaimantAndRecipient
