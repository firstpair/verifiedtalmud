import VerifiedTalmud.Catalog
/-! 66a:13–14. Compare one or two supporting witnesses with a pair of opponents in the argument about the captivity allegation. Model the proposed inference locally. No opponents and two opponents are the only alternatives here. -/
namespace Talmud.TwoAgainstTwoAndTheLoneWitnessInference
open Catalog

def paragraph13 : List String := ["היכי", "דמי", "אילימא", "דבי", "תרי", "אמרי", "אישתבאי", "ובי", "תרי", "אמרי", "לא", "אישתבאי", "מאי", "חזית", "דסמכת", "אהני", "סמוך", "אהני"]
def paragraph14 : List String := ["אלא", "בעד", "אחד", "וטעמא", "דקא", "מכחשי", "ליה", "בי", "תרי", "הא", "לאו", "הכי", "מהימן"]

def words : List String := paragraph13 ++ paragraph14
inductive Balance where | unresolved | contradicted | credited deriving DecidableEq
abbrev proposed (pairFor pairAgainst : Bool) := if pairAgainst then (if pairFor then Balance.unresolved else .contradicted) else .credited

theorem textualCase (p : Bool) :
    ((words.drop 3).take 9 = ["דבי", "תרי", "אמרי", "אישתבאי", "ובי", "תרי", "אמרי", "לא", "אישתבאי"] ∧
     (words.drop 12).take 6 = ["מאי", "חזית", "דסמכת", "אהני", "סמוך", "אהני"]) ∧
    (proposed p true = .unresolved ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    ((words.drop 18).take 13 = ["אלא", "בעד", "אחד", "וטעמא", "דקא", "מכחשי", "ליה", "בי", "תרי", "הא", "לאו", "הכי", "מהימן"]) ∧
    (proposed false a = .credited ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoAgainstTwoAndTheLoneWitnessInference
