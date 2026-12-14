import VerifiedTalmud.Catalog
/-! 7b:3–5. The first flag marks Rabbi Yosei’s view, the second that she is still married to him, the third that the husband agrees. The first tanna returns it when the husband agrees; Rabbi Yosei when she is still married, not after widowhood or divorce. Rabbi Yosei of the baraita is rabbi-yose-b-chalafta. Rabbi Yosei holds the document keeps its standing and does not fear payment (0); the Rabbis fear it (1). -/
namespace Talmud.MarriageDocumentFoundInTheMarket
open Catalog

def paragraph3 : List String := ["ורבי", "יוסי", "אומר", "הרי", "הוא", "בחזקתו", "ולא", "חיישינן", "לפירעון", "ולא", "חייש", "ר'", "יוסי", "לפירעון"]
def paragraph4 : List String := ["והתניא", "מצא", "שטר", "כתובה", "בשוק", "בזמן", "שהבעל", "מודה", "יחזיר", "לאשה", "אין", "הבעל", "מודה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]
def paragraph5 : List String := ["רבי", "יוסי", "אומר", "עודה", "תחת", "בעלה", "יחזיר", "לאשה", "נתארמלה", "או", "נתגרשה", "לא", "יחזיר", "לא", "לזה", "ולא", "לזה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev returnToWife (yoseView stillMarried husbandAgrees : Bool) : Bool := if yoseView then stillMarried else husbandAgrees
abbrev fearsPayment (p : Person) : Nat := if p = «rabbi-yose-b-chalafta» then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["ורבי", "יוסי", "אומר"]) else
  false

theorem textualCase (y m a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 8 = ["רבי", "יוסי", "אומר", "עודה", "תחת", "בעלה", "יחזיר", "לאשה"]) ∧
    (returnToWife y m a = true ↔ ((y = true ∧ m = true) ∨ (y = false ∧ a = true))) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases m <;> cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["הרי", "הוא", "בחזקתו", "ולא", "חיישינן", "לפירעון"]) ∧
    (fearsPayment «rabbi-yose-b-chalafta» = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarriageDocumentFoundInTheMarket
