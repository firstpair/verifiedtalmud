import VerifiedTalmud.Catalog
/-! 54a:26. The first flag selects the version about trampling. The other flags say whether the student fits each description. Under the first version the second description is irrelevant. -/
namespace Talmud.BeastLikeStudy
open Catalog

def words : List String := ["אמר", "רב", "הונא", "מ\"ד", "(תהלים", "סח,", "יא)", "חיתך", "ישבו", "בה", "תכין", "בטובתך", "לעני", "אלהים", "אם", "אדם", "משים", "עצמו", "כחיה", "זו", "שדורסת", "ואוכלת", "ואיכא", "דאמרי", "שמסרחת", "ואוכלת", "תלמודו", "מתקיים", "בידו", "ואם", "לאו", "אין", "תלמודו", "מתקיים", "בידו", "ואם", "עושה", "כן", "הקדוש", "ברוך", "הוא", "עושה", "לו", "סעודה", "בעצמו", "שנאמר", "תכין", "בטובתך", "לעני", "אלהים"]

abbrev eatsUnder (first tramples soils : Bool) := if first then tramples else soils

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 20).take 6 = ["שדורסת", "ואוכלת", "ואיכא", "דאמרי", "שמסרחת", "ואוכלת"]) ∧
    (eatsUnder true t s = eatsUnder false t s ↔ t = s) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 9 = ["תלמודו", "מתקיים", "בידו", "ואם", "לאו", "אין", "תלמודו", "מתקיים", "בידו"]) ∧
    (eatsUnder true t a = eatsUnder true t b) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> cases b <;> decide

end Talmud.BeastLikeStudy
