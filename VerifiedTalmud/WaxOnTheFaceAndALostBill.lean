import VerifiedTalmud.Catalog
/-! 120a:11–13. The flag marks a visible face. Abba bar Marta, also called Abba bar Minyumi, covered his face with wax on a rag, so they did not know him. The flag marks a bill found tied to a purse, money bag or ring. Such a bill is valid even after a long time. -/
namespace Talmud.WaxOnTheFaceAndALostBill
open Catalog

def paragraph11 : List String := ["אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי", "הוה", "מסקי", "ביה", "דבי", "ריש", "גלותא", "זוזי", "אייתי", "קירא", "דבק", "בבלייתא", "דבק", "באפותיה", "חלף", "קמייהו", "ולא", "בשקרוה:"]
def paragraph12 : List String := ["אע\"פ", "שיש", "סימנין", "וכו':", "למימרא", "דסימנין", "לאו", "דאורייתא"]
def paragraph13 : List String := ["ורמינהי", "מצאו", "קשור", "בכיס", "ובארנקי", "ובטבעת", "או", "שנמצא", "בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev recognized (faceVisible : Bool) : Bool := faceVisible
abbrev billValid (tiedInPurse : Bool) : Bool := tiedInPurse

def inPassage (p : Person) : Bool :=
  if p = «abba-b-marta» then decide ((words.drop 0).take 3 = ["אבא", "בר", "מרתא"]) else
  false

theorem textualCase  :
    (inPassage «abba-b-marta» = true ∧
     (words.drop 20).take 3 = ["חלף", "קמייהו", "ולא"]) ∧
    (recognized false = false ∧ recognized true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-b-marta» = true ∧
     (words.drop 33).take 5 = ["מצאו", "קשור", "בכיס", "ובארנקי", "ובטבעת"]) ∧
    (billValid true = true ∧ billValid false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaxOnTheFaceAndALostBill
