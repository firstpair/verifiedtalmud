import VerifiedTalmud.Catalog
/-! 54a:11–12. Distinguish demanding payment from sale, collateral, and designation for recovery. The issue is continued support. The answer limits the contrast to the demand for payment. Each disposition has the same effect in either venue. -/
namespace Talmud.ClaimingAndAssigningTheMarriageContract
open Catalog

def paragraph11 : List String := ["ולא", "והתניא", "מכרה", "כתובתה", "ומשכנה", "כתובתה", "עשתה", "כתובתה", "אפותיקי", "לאחר", "אין", "לה", "מזונות", "הני", "אין", "אבל", "תובעת", "לא"]
def paragraph12 : List String := ["הני", "בין", "בבית", "דין", "בין", "שלא", "בבית", "דין", "תובעת", "בבית", "דין", "אין", "שלא", "בב\"ד", "לא:"]

def words : List String := paragraph11 ++ paragraph12
inductive Action where | sell | pledge | designate | demand deriving DecidableEq
open Action
abbrev losesSupport (a : Action) (inCourt : Bool) := a ≠ demand ∨ inCourt = true

theorem textualCase (a : Action) :
    ((words.drop 2).take 11 = ["מכרה", "כתובתה", "ומשכנה", "כתובתה", "עשתה", "כתובתה", "אפותיקי", "לאחר", "אין", "לה", "מזונות"] ∧
     (words.drop 13).take 5 = ["הני", "אין", "אבל", "תובעת", "לא"]) ∧
    (¬ losesSupport a false ↔ a = demand) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Action) :
    ((words.drop 18).take 15 = ["הני", "בין", "בבית", "דין", "בין", "שלא", "בבית", "דין", "תובעת", "בבית", "דין", "אין", "שלא", "בב\"ד", "לא:"]) ∧
    ((losesSupport a true ∧ ¬ losesSupport a false) ↔ a = demand) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ClaimingAndAssigningTheMarriageContract
