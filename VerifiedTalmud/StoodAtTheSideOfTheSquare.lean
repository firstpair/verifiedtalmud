import VerifiedTalmud.Catalog
/-! 21a:11. First flag: the animal left the square; second: it stood at the side of the square and ate. The same flags: it left the square, went and stood at its side. Merely leaving without standing there does not yield full payment. -/
namespace Talmud.StoodAtTheSideOfTheSquare
open Catalog

def words : List String := ["ולשמואל", "היכי", "משכחת", "לה", "דמחייב", "כגון", "דשבקתה", "לרחבה", "ואזלה", "וקמה", "בצידי", "רחבה"]

abbrev fullPayment (leftSquare stoodAtSide : Bool) : Bool := leftSquare && stoodAtSide

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ולשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["ולשמואל", "היכי", "משכחת", "לה", "דמחייב"]) ∧
    (fullPayment true true = true ∧ fullPayment false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["דשבקתה", "לרחבה", "ואזלה", "וקמה", "בצידי", "רחבה"]) ∧
    (fullPayment true false = false ∧ fullPayment l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.StoodAtTheSideOfTheSquare
