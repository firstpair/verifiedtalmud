import VerifiedTalmud.Catalog
/-! 47a:14–15. The flags mark sinning and causing the masses to sin. One who does both is not given the opportunity to repent. The flags mark the left hand pushing away and the right hand drawing near. Rabbi Shimon ben Elazar requires both together. -/
namespace Talmud.ShimonBenElazarOnLeftAndRightHands
open Catalog

def paragraph14 : List String := ["יומא", "חד", "הוה", "קרי", "קרית", "שמע", "אתא", "לקמיה", "הוה", "בדעתיה", "לקבוליה", "אחוי", "ליה", "בידיה", "סבר", "מדחא", "דחי", "ליה", "אזל", "זקף", "לבינתא", "פלחא", "אמר", "ליה", "חזור", "בך", "א\"ל", "כך", "מקובלני", "ממך", "כל", "החוטא", "ומחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה", "דאמר", "מר", "[יש\"ו]", "כישף", "והסית", "והדיח", "והחטיא", "את", "ישראל"]
def paragraph15 : List String := ["תניא", "רבי", "שמעון", "בן", "אלעזר", "אומר", "יצר", "תינוק", "ואשה", "תהא", "שמאל", "דוחה", "וימין", "מקרבת"]

def words : List String := paragraph14 ++ paragraph15
abbrev canRepent (sins causesManyToSin : Bool) := !(sins && causesManyToSin)
abbrev balanced (leftPushes rightDraws : Bool) := leftPushes && rightDraws

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 50).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 30).take 10 = ["כל", "החוטא", "ומחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה"]) ∧
    (canRepent true true = false ∧ canRepent s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 58).take 5 = ["תהא", "שמאל", "דוחה", "וימין", "מקרבת"]) ∧
    (balanced true true = true ∧ balanced l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShimonBenElazarOnLeftAndRightHands
