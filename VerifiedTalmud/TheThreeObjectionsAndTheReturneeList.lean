import VerifiedTalmud.Catalog
/-! 70a:4–5. The proposed proof needs the disputed status, actual children and their presence at the place of departure. The text names a returning group and then its difficulty establishing ancestry. This checks the order without equating unknown ancestry with a particular legal status. -/
namespace Talmud.TheThreeObjectionsAndTheReturneeList
open Catalog

def paragraph4 : List String := ["הניחא", "למ\"ד", "הולד", "ממזר", "אלא", "למאן", "דאמר", "הולד", "כשר", "מאי", "איכא", "למימר", "ותו", "ממאי", "דהוו", "ליה", "בני", "דילמא", "לא", "הוו", "ליה", "בני", "ותו", "ממאי", "דהכא", "הוו", "להו", "וסליקו", "דילמא", "התם", "הוו"]
def paragraph5 : List String := ["אלא", "מהכא", "(נחמיה", "ז,", "סא)", "ואלה", "העולים", "מתל", "מלח", "תל", "חרשא", "כרוב", "אדון", "ואמר", "ולא", "יכלו", "להגיד", "בית", "אבותם", "וזרעם", "אם", "מישראל", "הם", "תל", "מלח", "אלו", "בני", "אדם", "שדומים", "מעשיהם", "למעשה", "סדום", "שנהפכה", "לתל", "מלח", "תל", "חרשא", "זה", "שקורא", "אבא", "ואמו", "משתקתו"]

def words : List String := paragraph4 ++ paragraph5
abbrev route60 (status children resident : Bool) := status && children && resident
abbrev list60 := (paragraph5.idxOf "העולים",paragraph5.idxOf "אבותם")

def inPassage (p : Person) : Bool :=
  if p = «nehemiah» then decide ((words.drop 33).take 1 = ["(נחמיה"]) else
  false

theorem textualCase (s c l : Bool) :
    (inPassage «nehemiah» = true ∧
     (words.drop 4).take 8 = ["אלא", "למאן", "דאמר", "הולד", "כשר", "מאי", "איכא", "למימר"] ∧
     (words.drop 17).take 5 = ["דילמא", "לא", "הוו", "ליה", "בני"] ∧
     (words.drop 28).take 3 = ["דילמא", "התם", "הוו"]) ∧
    (route60 s c l = false ↔ s = false ∨ c = false ∨ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases l <;> decide

theorem consequence  :
    (inPassage «nehemiah» = true ∧
     (words.drop 31).take 7 = ["אלא", "מהכא", "(נחמיה", "ז,", "סא)", "ואלה", "העולים"] ∧
     (words.drop 45).take 9 = ["ולא", "יכלו", "להגיד", "בית", "אבותם", "וזרעם", "אם", "מישראל", "הם"]) ∧
    (list60.1 < list60.2 ∧ list60.2 < paragraph5.idxOf "וזרעם" ∧ paragraph5.idxOf "וזרעם" < paragraph5.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeObjectionsAndTheReturneeList
