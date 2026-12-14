import VerifiedTalmud.Catalog
/-! 32b:8–9. A true flag marks one written in the manner of a letter. The flags mark hanging it on a stick and placing it behind the door. -/
namespace Talmud.MezuzaAsLetterOrOnStick
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "כתבה", "אגרת", "פסולה", "מ\"ט", "אתיא", "כתיבה", "כתיבה", "מספר"]
def paragraph9 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "תלאה", "במקל", "פסולה", "מ\"ט", "בשעריך", "בעינן", "תניא", "נמי", "הכי", "תלאה", "במקל", "או", "שהניחה", "אחר", "הדלת", "סכנה", "ואין", "בה", "מצוה"]

def words : List String := paragraph8 ++ paragraph9
abbrev writingValid (letterStyle : Bool) := !letterStyle
abbrev placeValid (onStick behindDoor : Bool) := !(onStick || behindDoor)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 5 = ["רב", "יהודה", "אמר", "שמואל", "כתבה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 2 = ["שמואל", "כתבה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 3 = ["כתבה", "אגרת", "פסולה"]) ∧
    (writingValid l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 10 = ["תלאה", "במקל", "או", "שהניחה", "אחר", "הדלת", "סכנה", "ואין", "בה", "מצוה"]) ∧
    (placeValid s d = true ↔ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.MezuzaAsLetterOrOnStick
