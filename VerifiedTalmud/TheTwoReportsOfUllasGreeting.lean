import VerifiedTalmud.Catalog
/-! 17a:6. The accounts differ on the form of the greeting. Both involve the closeness singled out by the discussion. Test the Gemara’s objection under the premise that Ulla’s caution applies to the reported greeting. This does not decide possible qualifications. -/
namespace Talmud.TheTwoReportsOfUllasGreeting
open Catalog

def words : List String := ["עולא", "כי", "הוה", "אתי", "מבי", "רב", "הוה", "מנשק", "להו", "לאחתיה", "אבי", "ידייהו", "ואמרי", "לה", "אבי", "חדייהו", "ופליגא", "דידיה", "אדידיה", "דאמר", "עולא", "קריבה", "בעלמא", "אסור", "משום", "לך", "לך", "אמרין", "נזירא", "סחור", "סחור", "לכרמא", "לא", "תקרב"]

inductive Report where | hands | other deriving DecidableEq
abbrev closeContact (_r : Report) := true
abbrev compatible (broad : Bool) (r : Report) := !(broad && closeContact r)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 10).take 6 = ["אבי", "ידייהו", "ואמרי", "לה", "אבי", "חדייהו"]) ∧
    (closeContact .hands = true ∧ closeContact .other = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Report) :
    (inPassage «ulla» = true ∧
     (words.drop 16).take 3 = ["ופליגא", "דידיה", "אדידיה"] ∧
     (words.drop 21).take 3 = ["קריבה", "בעלמא", "אסור"]) ∧
    (compatible true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheTwoReportsOfUllasGreeting
