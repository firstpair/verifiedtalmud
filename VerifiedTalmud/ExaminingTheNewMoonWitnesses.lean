import VerifiedTalmud.Catalog
/-! 23b:11–13. The elder of the first pair is examined, then the second, and if their words agree the testimony stands. The flag marks agreement. Abaye says it asks whether the moon’s curve was in front of the sun or behind it; one who says in front of the sun has said nothing. The flag marks “in front of the sun”. -/
namespace Talmud.ExaminingTheNewMoonWitnesses
open Catalog

def paragraph11 : List String := ["מתני׳", "כיצד", "בודקין", "את", "העדים", "זוג", "שבא", "ראשון", "בודקין", "אותו", "ראשון", "ומכניסין", "את", "הגדול", "שבהן", "ואומרין", "לו", "אמור", "כיצד", "ראית", "את", "הלבנה", "לפני", "החמה", "או", "לאחר", "החמה", "לצפונה", "או", "לדרומה", "כמה", "היה", "גבוה", "ולאין", "היה", "נוטה", "וכמה", "היה", "רחב", "אם", "אמר", "לפני", "החמה", "לא", "אמר", "כלום"]
def paragraph12 : List String := ["ואח\"כ", "היו", "מכניסין", "את", "השני", "ובודקין", "אותו", "אם", "נמצאו", "דבריהם", "מכוונים", "עדותן", "קיימת", "ושאר", "כל", "הזוגות", "שואלין", "אותן", "ראשי", "דברים", "לא", "שהיו", "צריכים", "להם", "אלא", "כדי", "שלא", "יצאו", "בפחי", "נפש", "בשביל", "שיהו", "רגילים", "לבוא:"]
def paragraph13 : List String := ["גמ׳", "היינו", "לפני", "החמה", "היינו", "לצפונה", "היינו", "לאחר", "החמה", "היינו", "לדרומה", "אמר", "אביי", "פגימתה", "לפני", "החמה", "או", "לאחר", "החמה", "אם", "אמר", "לפני", "החמה", "לא", "אמר", "כלום"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev stands (agree : Bool) : Bool := agree
abbrev valid (beforeSun : Bool) : Bool := !beforeSun

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 91).take 3 = ["אמר", "אביי", "פגימתה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 53).take 6 = ["אם", "נמצאו", "דבריהם", "מכוונים", "עדותן", "קיימת"]) ∧
    (stands true = true ∧ stands false = false ∧ stands m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 39).take 7 = ["אם", "אמר", "לפני", "החמה", "לא", "אמר", "כלום"]) ∧
    (valid true = false ∧ valid false = true ∧ valid b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ExaminingTheNewMoonWitnesses
