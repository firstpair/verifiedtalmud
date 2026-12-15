import VerifiedTalmud.Catalog
/-! 46b:3–4. The first coordinate denotes attachment to the opening clause. The second denotes an affirmative use of the rationale. Ravina attaches the words to the latter clause with a negation. Compare the two reports without choosing a numbered Ravina. -/
namespace Talmud.WhereTheBettermentClauseBelongs
open Catalog

def paragraph3 : List String := ["מפני", "תיקון", "העולם:", "מאי", "תיקון", "העולם", "איכא", "אמר", "רב", "ששת", "ארישא"]
def paragraph4 : List String := ["רבינא", "אמר", "לעולם", "אסיפא", "והכי", "קתני", "אין", "בזו", "מפני", "תיקון", "העולם:"]

def words : List String := paragraph3 ++ paragraph4
abbrev reading (sheshet : Bool) : Bool × Bool := if sheshet then (true,true) else (false,false)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 8 = ["מאי", "תיקון", "העולם", "איכא", "אמר", "רב", "ששת", "ארישא"]) ∧
    ((reading true).1 = true ∧ (reading true).2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 11).take 4 = ["רבינא", "אמר", "לעולם", "אסיפא"] ∧
     (words.drop 17).take 5 = ["אין", "בזו", "מפני", "תיקון", "העולם:"]) ∧
    ((reading r).1 = false → (reading r).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhereTheBettermentClauseBelongs
