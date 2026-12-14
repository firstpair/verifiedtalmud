import VerifiedTalmud.Catalog
/-! 3a:8–9. The mishna does not say “written for her sake.” The first flag marks such wording, the second Rabbah’s reason. A longer formula might be cut short by the agent. The first flag marks a longer formula, the second that the agent may cut it. -/
namespace Talmud.WhyRavaDoesNotFollowRabbah
open Catalog

def paragraph8 : List String := ["ורבא", "מאי", "טעמא", "לא", "אמר", "כרבה", "אמר", "לך", "מי", "קתני", "בפני", "נכתב", "לשמה", "בפני", "נחתם", "לשמה"]
def paragraph9 : List String := ["ורבה", "בדין", "הוא", "דליתני", "הכי", "אלא", "דאי", "מפשת", "ליה", "דיבורא", "אתי", "למגזייה"]

def words : List String := paragraph8 ++ paragraph9
abbrev ravaObjects (mishnaSaysForItsSake rabbahsReason : Bool) := !mishnaSaysForItsSake && rabbahsReason
abbrev agentWouldCut (longerFormula agentMayCut : Bool) := longerFormula && agentMayCut

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ורבא", "מאי", "טעמא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 16).take 3 = ["ורבה", "בדין", "הוא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 5 = ["מי", "קתני", "בפני", "נכתב", "לשמה"]) ∧
    (ravaObjects false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 21).take 7 = ["אלא", "דאי", "מפשת", "ליה", "דיבורא", "אתי", "למגזייה"]) ∧
    (agentWouldCut true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyRavaDoesNotFollowRabbah
