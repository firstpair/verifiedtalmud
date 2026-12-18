import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 20a:11–13. The number is the oven’s degree of impurity, the flag says the oven is viewed as filled with impurity. The oven is first degree, so the bread is second. Viewed as filled, the bread would be first degree. Rava cites a baraita that vessels inside an earthenware vessel are not made impure from its airspace, so the bread stays second degree. -/
namespace Talmud.OvenFilledWithImpurityBread
open Catalog

def paragraph11 : List String := ["תנן", "התם", "שרץ", "שנמצא", "בתנור", "הפת", "שבתוכו", "שניה", "מפני", "שהתנור", "תחלה"]
def paragraph12 : List String := ["אמר", "ליה", "רב", "אדא", "בר", "אהבה", "לרבא", "וניחזי", "להאי", "תנור", "כמאן", "דמלי", "טומאה", "דמי", "ותיהוי", "האי", "פת", "ראשונה"]
def paragraph13 : List String := ["אמר", "ליה", "לא", "סלקא", "דעתך", "דתניא", "יכול", "יהו", "כל", "הכלים", "מטמאין", "מאויר", "כלי", "חרס"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev breadDegree (ovenDegree : Nat) (viewedAsFilled : Bool) : Nat := if viewedAsFilled then 1 else ovenDegree + 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 16).take 3 = ["אהבה", "לרבא", "וניחזי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((paragraph12.drop 2).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase  :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["הפת", "שבתוכו", "שניה", "מפני", "שהתנור", "תחלה"]) ∧
    (breadDegree 1 false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-adda-bar-ahava-unspecified» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 35).take 8 = ["יכול", "יהו", "כל", "הכלים", "מטמאין", "מאויר", "כלי", "חרס"]) ∧
    (breadDegree 1 true = 1 ∧ breadDegree 1 false ≠ breadDegree 1 true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OvenFilledWithImpurityBread
