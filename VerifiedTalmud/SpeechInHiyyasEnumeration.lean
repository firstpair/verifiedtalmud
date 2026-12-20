import VerifiedTalmud.Catalog
/-! 5a:12, 5a:13. In Rabbi Ḥiyya’s enumeration, sacrificial intent is outside the subject. The informer is excluded here as speech alone. Model these two proposed filters without deciding independent liability. The text couples the accusation to an act. The next objection adds a separate possibility, statutory treatment as action, for conspiring witnesses. -/
namespace Talmud.SpeechInHiyyasEnumeration
open Catalog

def paragraph12 : List String := ["וליתני", "בשלמא", "מפגל", "בקדשים", "לא", "קמיירי", "אלא", "מוסר", "מאי", "טעמא", "לא", "תני", "שאני", "מוסר", "דדיבורא", "ובדיבורא", "לא", "קמיירי"]
def paragraph13 : List String := ["והא", "מוציא", "שם", "רע", "דדיבורא", "הוא", "וקתני", "דיבורא", "דאית", "ביה", "מעשה", "הוא"]
def context5ap10 : List String := ["בשלמא", "לתנא", "דידן", "תנא", "מניינא", "למעוטי", "דר'", "אושעיא", "ור'", "אושעיא", "תנא", "מניינא", "למעוטי", "דרבי", "חייא", "אלא", "מניינא", "דרבי", "חייא", "למעוטי", "מאי"]
def context5ap11 : List String := ["למעוטי", "מוסר", "ומפגל"]
def context5ap14 : List String := ["והא", "עדים", "זוממין", "דיבורא", "דלית", "ביה", "מעשה", "הוא", "וקתני", "התם", "אע\"ג", "דלית", "ביה", "מעשה", "רחמנא", "קרייה", "מעשה", "דכתיב", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו"]
def words : List String := paragraph12 ++ paragraph13

def survivesFilter (sacred speechOnly statutoryAct : Bool) :=
  !sacred && (!speechOnly || statutoryAct)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((context5ap10.drop 16).take 3 = ["מניינא", "דרבי", "חייא"]) else
  false

theorem omissions (speech status : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (context5ap11.drop 0).take 3 = ["למעוטי", "מוסר", "ומפגל"] ∧
     (words.drop 2).take 4 = ["מפגל", "בקדשים", "לא", "קמיירי"] ∧
     (words.drop 12).take 6 = ["שאני", "מוסר", "דדיבורא", "ובדיבורא", "לא", "קמיירי"]) ∧
    (survivesFilter true speech status = false ∧ survivesFilter false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases speech <;> cases status <;> decide

theorem speechAndAct (speechAlone assigned : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (context5ap14.drop 14).take 3 = ["רחמנא", "קרייה", "מעשה"] ∧
     (words.drop 18).take 7 = ["והא", "מוציא", "שם", "רע", "דדיבורא", "הוא", "וקתני"] ∧
     (words.drop 25).take 5 = ["דיבורא", "דאית", "ביה", "מעשה", "הוא"]) ∧
    ((survivesFilter false speechAlone assigned = false ↔ speechAlone = true ∧ assigned = false)) := by
  refine ⟨by decide, ?_⟩
  cases speechAlone <;> cases assigned <;> decide

end Talmud.SpeechInHiyyasEnumeration
