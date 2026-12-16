import VerifiedTalmud.Catalog
/-! 111b:10. Distinguish absence of a square from an existing square outside the boundary. The location flag matters only for an existing square. Creating a square presupposes absence. Incorporating one presupposes existence. -/
namespace Talmud.AnAbsentOrExternalSquare
open Catalog

def words : List String := ["שנאמר", "(דברים", "יג,", "יז)", "ואת", "כל", "שללה", "תקבוץ", "אל", "תוך", "רחבה", "וגו'", "אם", "אין", "לה", "רחוב", "עושין", "לה", "רחוב", "היתה", "רחבה", "חוצה", "לה", "כונסין", "אותה", "לתוכה"]

abbrev lacks106 (existsSquare inside : Bool) := !(existsSquare && inside)
abbrev create106 (existsSquare : Bool) := !existsSquare
abbrev include106 (existsSquare inside : Bool) := existsSquare && !inside

theorem textualCase (e i : Bool) :
    ((words.drop 12).take 7 = ["אם", "אין", "לה", "רחוב", "עושין", "לה", "רחוב"] ∧
     (words.drop 19).take 7 = ["היתה", "רחבה", "חוצה", "לה", "כונסין", "אותה", "לתוכה"]) ∧
    (lacks106 e i = true ↔ create106 e = true ∨ include106 e i = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

theorem consequence (e i : Bool) :
    ((words.drop 16).take 3 = ["עושין", "לה", "רחוב"] ∧
     (words.drop 23).take 3 = ["כונסין", "אותה", "לתוכה"]) ∧
    ((create106 e && include106 e i) = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.AnAbsentOrExternalSquare
