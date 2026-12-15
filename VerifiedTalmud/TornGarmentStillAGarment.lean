import VerifiedTalmud.Catalog
/-! 94b:15–16. The first flag says the garment was torn, the second that a piece large enough for a small cloth was left. A torn garment is no longer a garment, so how can it be laundered in a sacred place? The objector is Ravina. If enough is left for a small cloth, it stays joined and is still a garment. -/
namespace Talmud.TornGarmentStillAGarment
open Catalog

def paragraph15 : List String := ["גמ׳", "מתקיף", "לה", "רבינא", "קורעו", "בגד", "אמר", "רחמנא", "ולאו", "בגד", "הוא"]
def paragraph16 : List String := ["דמשייר", "ביה", "כדי", "מעפורת", "איני", "והאמר", "רב", "הונא", "ל\"ש", "אלא", "שלא", "שייר", "בה", "כדי", "מעפורת", "אבל", "שייר", "בה", "כדי", "מעפורת", "חבור", "הוי"]

def words : List String := paragraph15 ++ paragraph16
abbrev stillGarment (torn leftCloth : Bool) : Bool := !torn || leftCloth

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["רבינא"]) else
  if p = «rav-huna» then decide ((words.drop 17).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 7 = ["קורעו", "בגד", "אמר", "רחמנא", "ולאו", "בגד", "הוא"]) ∧
    (stillGarment true false = false ∧ stillGarment false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 26).take 7 = ["אבל", "שייר", "בה", "כדי", "מעפורת", "חבור", "הוי"]) ∧
    (stillGarment true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TornGarmentStillAGarment
