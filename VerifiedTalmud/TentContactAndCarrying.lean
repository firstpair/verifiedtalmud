import VerifiedTalmud.Catalog
/-! 61a:1–5. Under Ravina’s reading, model contact and carrying as independent routes, with other prerequisites fixed. Leave his numbered identity open. Compare allowing and excluding the tent route, holding exposure under the tent fixed. -/
namespace Talmud.TentContactAndCarrying
open Catalog

def paragraph1 : List String := ["קברי", "עובדי", "כוכבים", "אינן", "מטמאין", "באהל", "שנא'", "(יחזקאל", "לד,", "לא)", "ואתן", "צאני", "צאן", "מרעיתי", "אדם", "אתם", "אתם", "קרויין", "אדם", "ואין", "העובדי", "כוכבים", "קרויין", "אדם"]
def paragraph2 : List String := ["מיתיבי", "(במדבר", "לא,", "מ)", "ונפש", "אדם", "ששה", "עשר", "אלף", "משום", "בהמה"]
def paragraph3 : List String := ["(יונה", "ד,", "יא)", "אשר", "יש", "בה", "הרבה", "משתים", "עשרה", "רבוא", "אדם", "אשר", "לא", "ידע", "בין", "ימינו", "לשמאלו", "(ובהמה", "רבה)", "משום", "בהמה"]
def paragraph4 : List String := ["(במדבר", "לא,", "יט)", "כל", "הורג", "נפש", "וכל", "נוגע", "בחלל", "תתחטאו", "דלמא", "איקטיל", "חד", "מישראל", "ורבנן", "לא", "נפקד", "ממנו", "איש", "ור'", "שמעון", "בן", "יוחי", "לא", "נפקד", "ממנו", "איש", "לעבירה"]
def paragraph5 : List String := ["רבינא", "אמר", "נהי", "דמעטינהו", "קרא", "מאטמויי", "באהל", "דכתיב", "(במדבר", "יט,", "יד)", "אדם", "כי", "ימות", "באהל", "ממגע", "ומשא", "מי", "מעטינהו", "קרא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev independentRoute (contact carrying : Bool) := contact || carrying
abbrev reached (tent excluded contact carrying : Bool) := (tent && !excluded) || independentRoute contact carrying

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["(יחזקאל"]) else
  if p = «jonah» then decide ((words.drop 35).take 1 = ["(יונה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 76).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (t c : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «jonah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 7 = ["כל", "הורג", "נפש", "וכל", "נוגע", "בחלל", "תתחטאו"] ∧
     (words.drop 99).take 5 = ["ממגע", "ומשא", "מי", "מעטינהו", "קרא:"]) ∧
    (reached t true c false = c ∧ reached t true false true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (c k : Bool) :
    (inPassage «ezekiel» = true ∧
     inPassage «jonah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 95).take 4 = ["אדם", "כי", "ימות", "באהל"] ∧
     (words.drop 99).take 5 = ["ממגע", "ומשא", "מי", "מעטינהו", "קרא:"]) ∧
    (reached true true c k ≠ reached true false c k ↔ c = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

end Talmud.TentContactAndCarrying
