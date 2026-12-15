import VerifiedTalmud.Catalog
/-! 99b:20–21. The two flags denote disclosure of personal acquittal and of colleagues voting for liability. The benefits concern avoiding doubtful consumption and doubtful taking. Neither requires a report of individual votes. -/
namespace Talmud.TwoBenefitsWithoutDisclosingVotes
open Catalog

def paragraph20 : List String := ["והתניא", "לכשיצא", "לא", "יאמר", "אני", "מזכה", "וחבירי", "מחייבין", "אבל", "מה", "אעשה", "שחבירי", "רבו", "עלי", "ועל", "זה", "נאמר", "(משלי", "יא,", "יג)", "הולך", "רכיל", "מגלה", "סוד"]
def paragraph21 : List String := ["אלא", "תרתי", "למעליותא", "דלא", "אוכלך", "ספק", "איסורא", "ומנעך", "מספק", "גזילה"]

def words : List String := paragraph20 ++ paragraph21
abbrev disclosure (own others : Bool) := own && others
abbrev benefits (avoidFood avoidTaking : Bool) := (if avoidFood then 1 else 0) + (if avoidTaking then 1 else 0)

theorem textualCase (a b : Bool) :
    ((words.drop 2).take 6 = ["לא", "יאמר", "אני", "מזכה", "וחבירי", "מחייבין"] ∧
     (words.drop 20).take 4 = ["הולך", "רכיל", "מגלה", "סוד"]) ∧
    (disclosure a b = true → b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (f t : Bool) :
    ((words.drop 24).take 10 = ["אלא", "תרתי", "למעליותא", "דלא", "אוכלך", "ספק", "איסורא", "ומנעך", "מספק", "גזילה"]) ∧
    (benefits f t = 2 ↔ f = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.TwoBenefitsWithoutDisclosingVotes
