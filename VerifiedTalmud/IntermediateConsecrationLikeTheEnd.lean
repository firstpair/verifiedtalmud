import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55a:2–3. Stage 0 is the initial consecration, 1 the intermediate stage, 2 the ultimate stage. Ravina answers Rav Aḥa of Difti (written מדיפתי, the catalog’s מדפתי) that the intermediate stage is like the ultimate one, where no fifth is added; at the initial stage it is added. Ravina is taken to be ravina-(i). Ravina argues that a redeemed item that takes on sanctity resembles the ultimate stage, which likewise does so. Rav Zutra son of Rav Mari, who asks the question, is left unnamed because the catalog has only Mar Zutra son of Rav Mari. -/
namespace Talmud.IntermediateConsecrationLikeTheEnd
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "באמצע", "הקדש", "מיהא", "איתא", "ולוסיף", "נמי", "חומש", "אמר", "ליה", "הרי", "הוא", "כסוף", "הקדש", "מה", "סוף", "הקדש", "אינו", "מוסיף", "חומש", "אף", "אמצע", "הקדש", "אינו", "מוסיף", "חומש"]
def paragraph3 : List String := ["אמר", "ליה", "רב", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "מאי", "חזית", "דמדמית", "ליה", "לסוף", "הקדש", "נדמייה", "לתחילת", "הקדש", "א\"ל", "מסתברא", "לסוף", "הקדש", "הו\"ל", "לדמויי", "שכן", "נתפס", "מנתפס", "אדרבה", "לתחילת", "הקדש", "הוה", "ליה", "לדמויי", "שכן", "דבר", "שיש", "אחריו", "קדושה", "מדבר", "שיש", "אחריו", "קדושה"]

def words : List String := paragraph2 ++ paragraph3
abbrev addsFifth (stage : Nat) : Bool := decide (stage = 0)
abbrev treatedAs (stage : Nat) : Nat := if stage = 1 then 2 else stage

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 3 = ["רב", "אחא", "מדיפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 5).take 1 = ["לרבינא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 25).take 6 = ["אף", "אמצע", "הקדש", "אינו", "מוסיף", "חומש"]) ∧
    (addsFifth (treatedAs 1) = false ∧ addsFifth (treatedAs 0) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 54).take 3 = ["שכן", "נתפס", "מנתפס"]) ∧
    (treatedAs 1 = 2 ∧ treatedAs 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntermediateConsecrationLikeTheEnd
