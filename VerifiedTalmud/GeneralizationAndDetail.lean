import VerifiedTalmud.Catalog
/-! 42b:16–17. It is a generalization, then a detail of four items, then another generalization. Only things like the detail: movable property whose substance has monetary value; land and documents are excluded. -/
namespace Talmud.GeneralizationAndDetail
open Catalog

def paragraph16 : List String := ["גמ׳", "תשלומי", "כפל", "מנלן", "דתנו", "רבנן", "(שמות", "כב,", "ח)", "על", "כל", "דבר", "פשע", "כלל", "על", "שור", "ועל", "חמור", "ועל", "שה", "ועל", "שלמה", "פרט", "על", "כל", "אבדה", "חזר", "וכלל"]
def paragraph17 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המטלטל", "וגופו", "ממון"]

def words : List String := paragraph16 ++ paragraph17
abbrev details : List String := ["ox", "donkey", "sheep", "garment"]
abbrev covered (movable intrinsicValue : Bool) : Bool := movable && intrinsicValue

theorem textualCase  :
    ((words.drop 14).take 9 = ["על", "שור", "ועל", "חמור", "ועל", "שה", "ועל", "שלמה", "פרט"]) ∧
    (details.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m v : Bool) :
    ((words.drop 40).take 4 = ["דבר", "המטלטל", "וגופו", "ממון"]) ∧
    (covered true true = true ∧ covered false v = false ∧ covered m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases v <;> decide

end Talmud.GeneralizationAndDetail
