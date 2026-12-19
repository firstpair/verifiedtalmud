import VerifiedTalmud.Catalog
/-! 57b:1–2. A partners’ courtyard. They do not mind. -/
namespace Talmud.PartnersCourtyard
open Catalog

def paragraph1 : List String := ["הכא", "בחצר", "השותפין", "עסקינן", "דבהעמדה", "כדי", "לא", "קפדי", "אמחיצה", "קפדי"]
def paragraph2 : List String := ["ובהעמדה", "כדי", "לא", "קפדי", "והא", "תנן", "השותפין", "שנדרו", "הנאה", "זה", "מזה", "אסורין", "ליכנס", "לחצר"]

def words : List String := paragraph1 ++ paragraph2
abbrev mindStanding3805 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["הכא", "בחצר", "השותפין", "עסקינן"]) ∧
    (mindStanding3805 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["ובהעמדה", "כדי", "לא", "קפדי"]) ∧
    (mindStanding3805 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersCourtyard
