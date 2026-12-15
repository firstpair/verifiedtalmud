import VerifiedTalmud.Catalog
/-! 17b:1. Treat causing death as capacity to cause an impure carcass. The comparison to a thorn separates that capacity from intrinsic impurity. Vary the purity of the nonlethal creature. Both assignments preserve the premise about the snake. -/
namespace Talmud.ThornCounterexampleToTheSnakeInference
open Catalog

def words : List String := ["ומה", "נחש", "שממית", "ומרבה", "טומאה", "טהור", "שרץ", "שאינו", "ממית", "ומרבה", "טומאה", "אינו", "דין", "שיהא", "טהור", "ולא", "היא", "מידי", "דהוה", "אקוץ", "בעלמא"]

inductive Case where | snake | thorn | creeper deriving DecidableEq
abbrev causesDeath (x : Case) := x != .creeper
abbrev pureItself (candidate : Bool) (x : Case) := if x = .creeper then candidate else true

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["ומה", "נחש", "שממית", "ומרבה", "טומאה", "טהור"] ∧
     (words.drop 17).take 4 = ["מידי", "דהוה", "אקוץ", "בעלמא"]) ∧
    (causesDeath .snake = true ∧ pureItself c .snake = true ∧ causesDeath .thorn = true ∧ pureItself c .thorn = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 6).take 11 = ["שרץ", "שאינו", "ממית", "ומרבה", "טומאה", "אינו", "דין", "שיהא", "טהור", "ולא", "היא"]) ∧
    (pureItself c .snake = true ∧ causesDeath .creeper = false ∧ pureItself c .creeper = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThornCounterexampleToTheSnakeInference
