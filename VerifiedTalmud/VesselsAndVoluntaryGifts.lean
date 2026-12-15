import VerifiedTalmud.Catalog
/-! 50a:13. Group the two alternatives to the spoils reading as the question does. Test completion of the narrated sequence with the first two stages fixed. -/
namespace Talmud.VesselsAndVoluntaryGifts
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "כל", "ביזה", "שבזזו", "ישראל", "היינו", "דכתיב", "(זכריה", "יד,", "כ)", "והיה", "הסירות", "בבית", "ה'", "כמזרקים", "לפני", "המזבח", "אלא", "למ\"ד", "בהנך", "תרתי", "מאי", "והיה", "הסירות", "בבית", "ה'", "מילתא", "אחריתי", "קאמר", "דמתעתרי", "ישראל", "ומתנדבי", "ומייתי"]

abbrev separateReading (spoils : Bool) := !spoils
abbrev gifts (wealth donate bring : Bool) := wealth && donate && bring

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 9).take 1 = ["(זכריה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «zechariah» = true ∧
     (words.drop 3).take 4 = ["כל", "ביזה", "שבזזו", "ישראל"] ∧
     (words.drop 19).take 4 = ["אלא", "למ\"ד", "בהנך", "תרתי"] ∧
     (words.drop 28).take 3 = ["מילתא", "אחריתי", "קאמר"]) ∧
    (separateReading s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «zechariah» = true ∧
     (words.drop 31).take 4 = ["דמתעתרי", "ישראל", "ומתנדבי", "ומייתי"]) ∧
    (gifts true true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VesselsAndVoluntaryGifts
