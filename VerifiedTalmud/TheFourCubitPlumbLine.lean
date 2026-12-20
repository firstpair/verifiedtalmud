import VerifiedTalmud.Catalog
/-! 58b:6. Avimi and Rami bar Yeḥezkel both give four. Use the aligned reading in which reaching four outward from the rim counts as a slope. Measuring directly or subtracting the rim coordinate gives the same test. Measure the horizontal offset independently of depth. The transition from insufficient to sufficient offset occurs exactly when the earlier run is three. -/
namespace Talmud.TheFourCubitPlumbLine
open Catalog

def words : List String := ["וכי", "אין", "חוט", "המשקולת", "יורד", "כנגדו", "עד", "כמה", "אמר", "אבימי", "ד'", "וכן", "תני", "רמי", "בר", "יחזקאל", "ד':"]
def context58bp5 : List String := ["התם", "שאין", "חוט", "המשקולת", "יורד", "כנגדו", "הכא", "בחוט", "המשקולת", "יורד", "כנגדו"]


def slope (rim foot : Nat) := rim + 4 ≤ foot
def displacement (rim foot : Nat) := foot - rim

def inPassage (p : Person) : Bool :=
  if p = «avimi» then decide ((words.drop 8).take 2 = ["אמר", "אבימי"]) else
  if p = «rami-b-yechezkel» then decide ((words.drop 12).take 4 = ["תני", "רמי", "בר", "יחזקאל"]) else
  false

theorem sameThreshold (r f : Nat) :
    (inPassage «avimi» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (context58bp5.drop 6).take 5 = ["הכא", "בחוט", "המשקולת", "יורד", "כנגדו"] ∧
     (words.drop 0).take 8 = ["וכי", "אין", "חוט", "המשקולת", "יורד", "כנגדו", "עד", "כמה"] ∧
     (words.drop 8).take 3 = ["אמר", "אבימי", "ד'"] ∧
     (words.drop 11).take 6 = ["וכן", "תני", "רמי", "בר", "יחזקאל", "ד':"]) ∧
    (slope r f ↔ 4 ≤ displacement r f) := by
  refine ⟨by decide, ?_⟩
  unfold slope displacement
  omega

theorem edge (r x : Nat) :
    (inPassage «avimi» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (words.drop 6).take 11 = ["עד", "כמה", "אמר", "אבימי", "ד'", "וכן", "תני", "רמי", "בר", "יחזקאל", "ד':"]) ∧
    ((¬slope r (r+x) ∧ slope r (r+x+1)) ↔ x = 3) := by
  refine ⟨by decide, ?_⟩
  unfold slope
  omega

end Talmud.TheFourCubitPlumbLine
