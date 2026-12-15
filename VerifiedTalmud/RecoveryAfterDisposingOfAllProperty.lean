import VerifiedTalmud.Catalog
/-! 148b:13–16. Treat consecration and abandonment as alternative contexts for the same question about intent. Keep intent independent for consecration, abandonment and charity. Each triple can occur in the model, leaving the legal questions open. -/
namespace Talmud.RecoveryAfterDisposingOfAllProperty
open Catalog

def paragraph13 : List String := ["איבעיא", "להו", "הקדיש", "כל", "נכסיו", "ועמד", "מהו", "מי", "אמרינן", "כל", "לגבי", "הקדש", "גמר", "ומקני", "או", "דלמא", "כל", "לגבי", "נפשיה", "לא", "גמר", "ומקני"]
def paragraph14 : List String := ["הפקיר", "כל", "נכסיו", "מהו", "מי", "אמרינן", "כיון", "דאף", "לעניים", "כעשירים", "גמר", "ומקני", "או", "דלמא", "כל", "לגבי", "נפשיה", "לא", "גמר", "ומקני"]
def paragraph15 : List String := ["חילק", "כל", "נכסיו", "לעניים", "מאי", "מי", "אמרינן", "צדקה", "ודאי", "מגמר", "גמר", "ומקני", "או", "דלמא", "כל", "לגבי", "נפשיה", "לא", "גמר", "ומקני", "תיקו"]
def paragraph16 : List String := ["(ל\"א", "הקדיש", "כל", "נכסיו", "מהו", "הפקיר", "כל", "נכסיו", "מהו", "חילק", "כל", "נכסיו", "לעניים", "מהו", "תיקו)"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev survives (finalIntent recovered : Bool) := finalIntent || !recovered
abbrev outcomes (temple commonAccess poor recovered : Bool) := (survives temple recovered, survives commonAccess recovered, survives poor recovered)

theorem textualCase (r : Bool) :
    ((words.drop 2).take 5 = ["הקדיש", "כל", "נכסיו", "ועמד", "מהו"] ∧
     (words.drop 22).take 4 = ["הפקיר", "כל", "נכסיו", "מהו"]) ∧
    (survives true r ≠ survives false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t p c : Bool) :
    ((words.drop 42).take 5 = ["חילק", "כל", "נכסיו", "לעניים", "מאי"] ∧
     (words.drop 62).take 1 = ["תיקו"]) ∧
    (outcomes t p c true = (t,p,c) ∧ outcomes t p c false = (true,true,true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> cases c <;> decide

end Talmud.RecoveryAfterDisposingOfAllProperty
