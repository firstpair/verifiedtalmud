import VerifiedTalmud.Catalog
/-! 58a:1–2. The first layer is forbidden; from then on two factors cause the growth and it is permitted. The first flag marks the first layer, the second that two factors are involved. All agree that the egg of a tereifa is forbidden because it grew in prohibition; Ameimar answers that it refers to a hen impregnated by the ground, with no permitted cause. The second flag is then false. -/
namespace Talmud.EggOfATereifaAndTheFirstLayer
open Catalog

def paragraph1 : List String := ["שיחלא", "קמא", "אסירא", "מכאן", "ואילך", "הוה", "ליה", "זה", "וזה", "גורם", "ומותר"]
def paragraph2 : List String := ["איתיביה", "רב", "אשי", "לאמימר", "ושוין", "בביצת", "טריפה", "שאסורה", "מפני", "שגדלה", "באיסור", "התם", "בדספנא", "מארעא"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (firstLayer twoCauses : Bool) : Bool := !firstLayer && twoCauses

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  if p = «amemar» then decide ((words.drop 14).take 1 = ["לאמימר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 0).take 11 = ["שיחלא", "קמא", "אסירא", "מכאן", "ואילך", "הוה", "ליה", "זה", "וזה", "גורם", "ומותר"]) ∧
    (permitted true t = false ∧ permitted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 15).take 7 = ["ושוין", "בביצת", "טריפה", "שאסורה", "מפני", "שגדלה", "באיסור"]) ∧
    (permitted f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.EggOfATereifaAndTheFirstLayer
