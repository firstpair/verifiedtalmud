import VerifiedTalmud.Catalog
/-! 21a:4–5. The flags say there are boards and that the well is in a public domain. The boards evidently serve to permit drawing water there. The first flag says the enclosure must hold the cow’s head and most of its body, the second that the cow drinks inside it. Requiring that space makes sense only if the cow drinks inside. -/
namespace Talmud.BoardsAroundTheWellAndTheCow
open Catalog

def paragraph4 : List String := ["מתקיף", "לה", "רב", "ענן", "אם", "כן", "מה", "הועילו", "פסי", "ביראות", "מה", "הועילו", "למלאות", "מהן"]
def paragraph5 : List String := ["אלא", "מה", "הועיל", "ראשה", "ורובה", "של", "פרה"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitsDrawing (boards wellInPublic : Bool) : Bool := boards || !wellInPublic
abbrev purposeful (spaceRequired cowDrinksInside : Bool) : Bool := !spaceRequired || cowDrinksInside
abbrev objector : Person := «rav-anan»

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "ענן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 6).take 4 = ["מה", "הועילו", "פסי", "ביראות"]) ∧
    (objector = «rav-anan» ∧ permitsDrawing true w = true ∧ permitsDrawing false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 14).take 7 = ["אלא", "מה", "הועיל", "ראשה", "ורובה", "של", "פרה"]) ∧
    (purposeful true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BoardsAroundTheWellAndTheCow
