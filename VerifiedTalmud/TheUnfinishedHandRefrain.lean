import VerifiedTalmud.Catalog
/-! 108b:13. Count the completed clauses in the repeated warning as a feature of the text. The page breaks just after another occurrence of the opening noun. The last clause therefore remains unfinished here. -/
namespace Talmud.TheUnfinishedHandRefrain
open Catalog

def words : List String := ["הוא", "היה", "אומר", "יד", "לעין", "תיקצץ", "יד", "לחוטם", "תיקצץ", "יד", "לפה", "תיקצץ", "יד", "לאוזן", "תיקצץ", "יד", "לחסודה", "תיקצץ", "יד", "לאמה", "תיקצץ", "יד", "לפי", "טבעת", "תיקצץ", "יד"]

abbrev starts253 := words.filter (fun w => w == "יד")
abbrev ends253 := words.filter (fun w => w == "תיקצץ")

theorem textualCase  :
    ((words.drop 3).take 3 = ["יד", "לעין", "תיקצץ"] ∧
     (words.drop 6).take 3 = ["יד", "לחוטם", "תיקצץ"] ∧
     (words.drop 9).take 3 = ["יד", "לפה", "תיקצץ"]) ∧
    (ends253.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["יד", "לפי", "טבעת", "תיקצץ", "יד"]) ∧
    (starts253.length = ends253.length + 1 ∧ words.getLast? = some "יד") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnfinishedHandRefrain
