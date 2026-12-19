import VerifiedTalmud.Catalog
/-! 98b:5–6. Not with in-laws. Written. -/
namespace Talmud.GroomInFatherInLawsHouse
open Catalog

def paragraph5 : List String := ["גמ׳", "למה", "לי", "למיתנא", "בית", "חתנות", "לבנו", "ובית", "אלמנות", "לבתו", "ליתני", "בית", "חתנות", "לבנו", "ולבתו", "ובית", "אלמנות", "לבנו", "ולבתו", "מלתא", "אגב", "אורחיה", "קמ\"ל", "דלא", "דרכא", "דחתנא", "למידר", "בי", "חמוה"]
def paragraph6 : List String := ["כדכתיב", "בספר", "בן", "סירא", "הכל", "שקלתי", "בכף", "מאזנים", "ולא", "מצאתי", "קל", "מסובין", "וקל", "מסובין", "חתן", "הדר", "בבית", "חמיו", "וקל", "מחתן", "אורח", "מכניס", "אורח", "וקל", "מאורח", "משיב", "דבר", "בטרם", "ישמע", "שנאמר", "(משלי", "יח,", "יג)", "משיב", "דבר", "בטרם", "ישמע", "אולת", "היא", "לו", "וכלמה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev light4780 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ben-sira» then decide ((words.drop 31).take 2 = ["בן", "סירא"]) else
  false

theorem textualCase  :
    (inPassage «ben-sira» = true ∧
     (words.drop 23).take 6 = ["דלא", "דרכא", "דחתנא", "למידר", "בי", "חמוה"]) ∧
    (light4780 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ben-sira» = true ∧
     (words.drop 29).take 4 = ["כדכתיב", "בספר", "בן", "סירא"]) ∧
    (light4780 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GroomInFatherInLawsHouse
