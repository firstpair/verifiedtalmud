import VerifiedTalmud.Catalog
import VerifiedTalmud.WineGuarantee
/-! 65b:16–66a:6. Check Geneiva’s instruction and the phrase that provokes the discussion on the following page. -/
namespace Talmud.WineInstruction
open Catalog

def orderWords : List String := ["גניבא", "יוצא", "בקולר", "הוה", "כי", "הוה", "קא", "נפיק", "אמר", "הבו", "ארבע", "מאה", "זוזי", "לרבי", "אבינא", "מחמרא", "דנהר", "פניא"]
def question : List String := ["חמרא", "לא", "קאמר", "דמי", "חמרא", "לא", "קאמר", "מחמרא", "קאמר"]

open WineGuarantee
def amount : List String → Option Nat
  | "ארבע" :: "מאה" :: "זוזי" :: _ => some (4*100)
  | _ => none
theorem continuity : orderWords.head? = some "גניבא" ∧ orderWords[15]? = some "מחמרא" ∧
    question[7]? = orderWords[15]? ∧ (test «geniva» 400 0 ∧ ¬ test «geniva» 399 0) := by
  simp [orderWords,question,test]
theorem recover (a b : Nat) : test «geniva» a b ↔
    ∃ n, amount (orderWords.drop 10) = some n ∧ n ≤ a+b := by simp [test,amount,orderWords]

end Talmud.WineInstruction
