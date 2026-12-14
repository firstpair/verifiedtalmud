import VerifiedTalmud.Catalog
/-! 114b:8–9. The first flag marks a day garment, the second the night. Returning a day garment at night, or a night garment by day, gives the debtor nothing he needs then. A day garment may be held at night and is returned by day; a night garment the reverse. The garment is returned when it is needed. -/
namespace Talmud.DayGarmentAndNightGarment
open Catalog

def paragraph8 : List String := ["תני", "רב", "שיזבי", "קמיה", "דרבא", "(שמות", "כב,", "כה)", "עד", "בא", "השמש", "תשיבנו", "לו", "זו", "כסות", "לילה", "(דברים", "כד,", "יג)", "השב", "תשיב", "לו", "את", "העבוט", "כבוא", "השמש", "זו", "כסות", "יום", "אמר", "ליה", "דיממא", "בליליא", "למה", "לי", "ודליליא", "ביממא", "למה", "לי"]
def paragraph9 : List String := ["אמר", "ליה", "איסמייה", "אמר", "ליה", "לא", "הכי", "קאמר", "עד", "בא", "השמש", "תשיבנו", "לו", "זו", "כסות", "יום", "שניתנה", "לחבול", "בלילה", "השב", "תשיב", "לו", "את", "העבוט", "כבוא", "השמש", "זו", "כסות", "לילה", "שניתנה", "לחבול", "ביום"]

def words : List String := paragraph8 ++ paragraph9
abbrev neededNow (dayGarment isNight : Bool) := dayGarment != isNight

def inPassage (p : Person) : Bool :=
  if p = «rav-sheizvi» then decide ((words.drop 0).take 3 = ["תני", "רב", "שיזבי"]) else
  if p = «rava» then decide ((words.drop 3).take 2 = ["קמיה", "דרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["דיממא", "בליליא", "למה", "לי"]) ∧
    (neededNow true true = false ∧ neededNow false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d n : Bool) :
    (inPassage «rav-sheizvi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["זו", "כסות", "יום", "שניתנה", "לחבול", "בלילה"]) ∧
    (neededNow d n = true ↔ d = !n) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.DayGarmentAndNightGarment
