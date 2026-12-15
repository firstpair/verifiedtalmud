import VerifiedTalmud.Catalog
/-! 78a:15–17. The first flag marks one unlike most of the congregation, the second that a transgression is involved. The Egyptian’s marriage involves no transgression, yet his daughter is unfit, so transgression is not the reason. The first flag marks one unlike most of the congregation, the second a transgression. The common feature of the Egyptian and the ḥalal is that they are unlike most of the congregation; so is the convert, and his daughter is unfit for the priesthood. -/
namespace Talmud.EgyptianAndHalalProveTheConvert
open Catalog

def paragraph15 : List String := ["לא", "תימא", "כהן", "גדול", "באלמנה", "יוכיח", "אלא", "אימא", "מצרי", "ראשון", "יוכיח"]
def paragraph16 : List String := ["מה", "למצרי", "ראשון", "שכן", "אינו", "ראוי", "לבא", "בקהל", "חלל", "יוכיח"]
def paragraph17 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שאינן", "ברוב", "קהל", "ובתו", "פסולה", "אף", "אני", "אביא", "את", "הגר", "שאינו", "ברוב", "קהל", "ובתו", "פסולה"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev daughterUnfit (unlikeMost transgression : Bool) : Bool := unlikeMost || (transgression && unlikeMost)

theorem textualCase (t : Bool) :
    ((words.drop 6).take 5 = ["אלא", "אימא", "מצרי", "ראשון", "יוכיח"]) ∧
    (daughterUnfit true false = true ∧ daughterUnfit true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 36).take 10 = ["אף", "אני", "אביא", "את", "הגר", "שאינו", "ברוב", "קהל", "ובתו", "פסולה"]) ∧
    (daughterUnfit true false = true ∧ daughterUnfit false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.EgyptianAndHalalProveTheConvert
