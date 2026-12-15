import VerifiedTalmud.Catalog
/-! 112b:12–14. Use the preceding ninety-day loan delay, measured in completed days. Fix all other procedural requirements. Use the final rejection of the creditor-land exception. Land refers to the target asset. -/
namespace Talmud.ImmediateWritAndMovableAssets
open Catalog

def paragraph12 : List String := ["והני", "מילי", "במלוה", "אבל", "בפקדון", "לאלתר", "כתבינן"]
def paragraph13 : List String := ["וכי", "כתבינן", "אמקרקעי", "אבל", "אמטלטלי", "לא", "דלמא", "שמיט", "ואכיל", "להו", "מלוה", "למטלטלי", "וכי", "אתי", "לוה", "ומייתי", "סהדי", "ומרע", "ליה", "לשטרא", "לא", "משכח", "מידי", "למיגבה"]
def paragraph14 : List String := ["ואי", "אית", "ליה", "מקרקעי", "למלוה", "כתבינן", "ולא", "היא", "אדרכתא", "אמטלטלי", "לא", "כתבינן", "אף", "על", "גב", "דאית", "ליה", "מקרקעי", "חיישינן", "שמא", "תכסיף"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev ready (deposit : Bool) (days : Nat) := deposit = true ∨ 90 ≤ days
abbrev writ (land deposit : Bool) (days : Nat) := land = true ∧ ready deposit days

theorem textualCase (n : Nat) :
    ((words.drop 0).take 7 = ["והני", "מילי", "במלוה", "אבל", "בפקדון", "לאלתר", "כתבינן"]) ∧
    (ready true n ∧ ¬ ready false n ↔ n < 90) := by
  refine ⟨by decide, ?_⟩
  simp [ready]

theorem consequence (n : Nat) :
    ((words.drop 7).take 6 = ["וכי", "כתבינן", "אמקרקעי", "אבל", "אמטלטלי", "לא"] ∧
     (words.drop 39).take 10 = ["אדרכתא", "אמטלטלי", "לא", "כתבינן", "אף", "על", "גב", "דאית", "ליה", "מקרקעי"]) ∧
    (writ true true n ∧ ¬ writ false true n) := by
  refine ⟨by decide, ?_⟩
  simp [writ, ready]

end Talmud.ImmediateWritAndMovableAssets
