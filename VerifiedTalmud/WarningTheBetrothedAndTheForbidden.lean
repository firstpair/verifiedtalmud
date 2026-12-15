import VerifiedTalmud.Catalog
/-! 25a:3–6. The flags mark that she is now married and that she was warned. The warning given in betrothal serves to make her drink once married. The flags mark that she is already forbidden to him and that the warning makes her forfeit her ketubah. It cannot forbid her, so Rava concludes it makes her forfeit the ketubah. -/
namespace Talmud.WarningTheBetrothedAndTheForbidden
open Catalog

def paragraph3 : List String := ["ת\"ש", "ארוסה", "ושומרת", "יבם", "לא", "שותות", "ולא", "נוטלות", "כתובה", "מישתא", "הוא", "דלא", "שתיא", "הא", "קנויי", "מקני", "לה", "למאי", "לאו", "להפסידה", "כתובתה"]
def paragraph4 : List String := ["אמר", "אביי", "לא", "לאוסרה", "עליו", "רב", "פפא", "אמר", "להשקותה", "כשהיא", "נשואה", "כדתניא", "אין", "מקנין", "לארוסה", "להשקותה", "כשהיא", "ארוסה", "אבל", "מקנין", "לארוסה", "להשקותה", "כשהיא", "נשואה"]
def paragraph5 : List String := ["אמר", "רבא", "ת\"ש", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין", "לא", "שותות", "ולא", "נוטלות", "כתובה"]
def paragraph6 : List String := ["מישתא", "הוא", "דלא", "שתיא", "הא", "קנויי", "מקני", "להו", "ולמאי", "אי", "לאוסרן", "עליו", "הא", "אסירן", "וקיימן", "אלא", "לאו", "להפסידן", "כתובתן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayDrink (married warned : Bool) : Bool := married && warned
abbrev warningHasEffect (alreadyForbidden forfeitsKetubah : Bool) : Bool := !alreadyForbidden || forfeitsKetubah

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 21).take 3 = ["אמר", "אביי", "לא"]) else
  if p = «rav-pappa» then decide ((words.drop 26).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rava» then decide ((words.drop 45).take 3 = ["אמר", "רבא", "ת\"ש"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 6 = ["אבל", "מקנין", "לארוסה", "להשקותה", "כשהיא", "נשואה"]) ∧
    (mayDrink true true = true ∧ mayDrink false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (k : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 76).take 10 = ["אי", "לאוסרן", "עליו", "הא", "אסירן", "וקיימן", "אלא", "לאו", "להפסידן", "כתובתן"]) ∧
    (warningHasEffect true false = false ∧ warningHasEffect true true = true ∧ warningHasEffect false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WarningTheBetrothedAndTheForbidden
