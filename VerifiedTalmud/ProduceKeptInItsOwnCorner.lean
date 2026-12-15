import VerifiedTalmud.Catalog
/-! 40a:10. Contrast indistinguishable mixed produce with a deposit kept in a corner of its own. Only the two storage arrangements in the teaching are modeled. -/
namespace Talmud.ProduceKeptInItsOwnCorner
open Catalog

def words : List String := ["תנא", "בד\"א", "שעירבן", "עם", "פירותיו", "אבל", "יחד", "לו", "קרן", "זוית", "אומר", "לו", "הרי", "שלך", "לפניך"]

inductive Accounting where | estimate | returnLot deriving DecidableEq
abbrev method (mixed : Bool) : Accounting := if mixed then .estimate else .returnLot

theorem textualCase  :
    ((words.drop 2).take 3 = ["שעירבן", "עם", "פירותיו"] ∧
     (words.drop 5).take 10 = ["אבל", "יחד", "לו", "קרן", "זוית", "אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (method false = .returnLot ∧ method true = .estimate) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 5).take 5 = ["אבל", "יחד", "לו", "קרן", "זוית"] ∧
     (words.drop 12).take 3 = ["הרי", "שלך", "לפניך"]) ∧
    (method a ≠ method b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ProduceKeptInItsOwnCorner
