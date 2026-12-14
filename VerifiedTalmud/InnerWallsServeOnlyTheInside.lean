import VerifiedTalmud.Catalog
/-! 25b:8–9. The first flag marks the fall of the outer wall, the second relying on the inner wall. Rav Beivai thought the orchard could rely on the mansion’s inner wall. The first flag marks walls made for the inside, the second the side they face. Rav Pappi answers that those walls were made for the inside, not the outside. -/
namespace Talmud.InnerWallsServeOnlyTheInside
open Catalog

def paragraph8 : List String := ["ההוא", "בוסתנא", "דהוה", "סמיך", "לגודא", "דאפדנא", "נפל", "אשיתא", "ברייתא", "דאפדנא", "סבר", "רב", "ביבי", "למימר", "ליסמוך", "אגודא", "גוויאתא"]
def paragraph9 : List String := ["אמר", "ליה", "רב", "פפי", "משום", "דאתו", "ממולאי", "אמריתו", "מילי", "מולייאתא", "הנך", "מחיצות", "לגואי", "עבידן", "לבראי", "לא", "עבידן"]

def words : List String := paragraph8 ++ paragraph9
abbrev bivisPlan (outerWallFell useInnerWall : Bool) : Bool := outerWallFell && useInnerWall
abbrev servesSide (madeForInside facingInside : Bool) : Bool := madeForInside == facingInside

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 10).take 4 = ["סבר", "רב", "ביבי", "למימר"]) else
  if p = «rav-pappi» then decide ((words.drop 17).take 4 = ["אמר", "ליה", "רב", "פפי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 14).take 3 = ["ליסמוך", "אגודא", "גוויאתא"]) ∧
    (bivisPlan true u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 27).take 7 = ["הנך", "מחיצות", "לגואי", "עבידן", "לבראי", "לא", "עבידן"]) ∧
    (servesSide true false = false ∧ servesSide true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerWallsServeOnlyTheInside
