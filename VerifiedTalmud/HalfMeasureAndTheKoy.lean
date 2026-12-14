import VerifiedTalmud.Catalog
/-! 74a:8–9. The first flag marks a full measure, the second a certain prohibition (not a koy), the third the reading that the baraita’s verse is only a support. Whatever carries punishment carries the prohibition; the baraita extends the prohibition to a koy and a half-measure through “all fat”, which the Gemara reads as rabbinic with a supporting verse. The flags are as above. The koy is a doubt; a verse would not be needed to include a doubt, so the baraita is rabbinic. On that reading a koy is not forbidden by Torah law even in a full measure. -/
namespace Talmud.HalfMeasureAndTheKoy
open Catalog

def paragraph8 : List String := ["איתיביה", "ר'", "יוחנן", "לריש", "לקיש", "אין", "לי", "אלא", "כל", "שישנו", "בעונש", "ישנו", "באזהרה", "כוי", "וחצי", "שיעור", "הואיל", "ואינו", "בעונש", "יכול", "אינו", "באזהרה", "ת\"ל", "(ויקרא", "ז,", "כג)", "כל", "חלב", "מדרבנן", "וקרא", "אסמכתא", "בעלמא"]
def paragraph9 : List String := ["הכי", "נמי", "מסתברא", "דאי", "סלקא", "דעתך", "דאורייתא", "כוי", "ספיקא", "הוא", "איצטריך", "קרא", "לאתויי", "ספיקא", "אי", "משום", "הא", "לא", "איריא", "קסברי"]

def words : List String := paragraph8 ++ paragraph9
abbrev torahLevel (fullMeasure certain rabbinicReading : Bool) := (fullMeasure && certain) || !rabbinicReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["יוחנן", "לריש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["לריש", "לקיש", "אין"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 5).take 8 = ["אין", "לי", "אלא", "כל", "שישנו", "בעונש", "ישנו", "באזהרה"]) ∧
    (torahLevel true true r = true ∧ torahLevel false c true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 10 = ["הכי", "נמי", "מסתברא", "דאי", "סלקא", "דעתך", "דאורייתא", "כוי", "ספיקא", "הוא"]) ∧
    (torahLevel f false true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalfMeasureAndTheKoy
