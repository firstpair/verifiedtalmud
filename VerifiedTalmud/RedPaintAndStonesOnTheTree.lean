import VerifiedTalmud.Catalog
/-! 77b:15–16. First flag: the practice has a healing or practical reason; second: it resembles an Amorite custom. A practice with a reason is not forbidden; one with none is forbidden. Loading the tree with stones weakens its strength, and the paint draws passers-by to pray for it, so both acts have a reason and are permitted though they resemble Amorite practice. -/
namespace Talmud.RedPaintAndStonesOnTheTree
open Catalog

def paragraph15 : List String := ["ואין", "קוברים", "אותה:", "אביי", "ורבא", "דאמרי", "תרווייהו", "כל", "דבר", "שיש", "בו", "רפואה", "אין", "בו", "משום", "דרכי", "האמורי", "אין", "בו", "רפואה", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph16 : List String := ["והתניא", "אילן", "שמשיר", "פירותיו", "סוקרו", "בסיקרא", "וטוענו", "באבנים", "בשלמא", "טוענו", "באבנים", "כי", "היכי"]

def words : List String := paragraph15 ++ paragraph16
abbrev forbidden (hasRemedy amoriteStyle : Bool) : Bool := amoriteStyle && !hasRemedy

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["ורבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 10 = ["כל", "דבר", "שיש", "בו", "רפואה", "אין", "בו", "משום", "דרכי", "האמורי"]) ∧
    (forbidden true a = false ∧ forbidden false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["סוקרו", "בסיקרא", "וטוענו", "באבנים"]) ∧
    (forbidden true a = false ∧ forbidden true true = forbidden true false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RedPaintAndStonesOnTheTree
