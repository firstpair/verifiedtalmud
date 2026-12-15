import VerifiedTalmud.Catalog
/-! 6a:8–9. Stage 1: he vowed but did not set aside an animal; stage 2: he set it aside but did not sacrifice it. Once the animal is set aside, one might say it is in God’s treasury wherever it is, so he would seem exempt; the verse teaches otherwise. -/
namespace Talmud.VowsSaidButNotSetAside
open Catalog

def paragraph8 : List String := ["חד", "דאמר", "ולא", "אפריש", "וחד", "אפריש", "ולא", "אקריב"]
def paragraph9 : List String := ["וצריכא", "דאי", "אשמעינן", "אמר", "ולא", "אפריש", "משום", "דלא", "קיימיה", "לדיבוריה", "אבל", "אפריש", "ולא", "אקריב", "אימא", "כל", "היכא", "דאיתיה", "בי", "גזא", "דרחמנא", "איתיה", "צריכא"]

def words : List String := paragraph8 ++ paragraph9
abbrev stage (said separated : Bool) : Nat := if separated then 2 else if said then 1 else 0
abbrev mightSeemExempt (said separated : Bool) : Bool := said && separated

theorem textualCase  :
    ((words.drop 0).take 8 = ["חד", "דאמר", "ולא", "אפריש", "וחד", "אפריש", "ולא", "אקריב"]) ∧
    (stage true false = 1 ∧ stage true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 8 = ["אימא", "כל", "היכא", "דאיתיה", "בי", "גזא", "דרחמנא", "איתיה"]) ∧
    (mightSeemExempt true true = true ∧ mightSeemExempt true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowsSaidButNotSetAside
