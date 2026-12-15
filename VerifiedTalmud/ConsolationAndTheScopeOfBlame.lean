import VerifiedTalmud.Catalog
/-! 8b:6. Compare the initial objection with the explanation that the mourner’s standing makes him representative of the generation. Model interpretations of the speech only. Within the two readings the reply changes the scope of responsibility. No causal claim about bereavement is assumed. -/
namespace Talmud.ConsolationAndTheScopeOfBlame
open Catalog

def words : List String := ["אתא", "לנחומי", "צעורי", "קמצער", "ליה", "הכי", "קאמר", "ליה", "חשיב", "את", "לאתפוסי", "אדרא"]

inductive Reading where | personal | communal deriving DecidableEq
abbrev assignsBlame (r : Reading) := r == .personal
abbrev representative (r : Reading) := r == .communal

theorem textualCase (r : Reading) :
    ((words.drop 0).take 5 = ["אתא", "לנחומי", "צעורי", "קמצער", "ליה"] ∧
     (words.drop 8).take 4 = ["חשיב", "את", "לאתפוסי", "אדרא"]) ∧
    (assignsBlame r = false ↔ r = .communal) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Reading) :
    ((words.drop 5).take 7 = ["הכי", "קאמר", "ליה", "חשיב", "את", "לאתפוסי", "אדרא"]) ∧
    ((representative r = true ∧ assignsBlame r = false) ↔ r = .communal) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConsolationAndTheScopeOfBlame
