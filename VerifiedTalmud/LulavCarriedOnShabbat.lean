import VerifiedTalmud.Catalog
/-! 42b:9–10. The first flag marks the danger seen when people grabbed lulavs on the Temple Mount; the second marks a first Festival day that falls on Shabbat. The first flag marks Rabba’s decree; the second marks the risk that a man carries the lulav to an expert to learn its use. -/
namespace Talmud.LulavCarriedOnShabbat
open Catalog

def paragraph9 : List String := ["למחר", "משכימין", "ובאין", "והחזנין", "זורקין", "אותם", "לפניהם", "והן", "מחטפין", "ומכין", "איש", "את", "חבירו", "וכשראו", "ב\"ד", "שבאו", "לידי", "סכנה", "התקינו", "שיהא", "כל", "אחד", "ואחד", "נוטל", "בביתו:"]
def paragraph10 : List String := ["גמ׳", "אמאי", "טלטול", "בעלמא", "הוא", "ולידחי", "שבת", "אמר", "רבה", "גזרה", "שמא", "יטלנו", "בידו", "וילך", "אצל", "בקי", "ללמוד"]

def words : List String := paragraph9 ++ paragraph10
abbrev takesAtHome (danger firstDayShabbat : Bool) : Bool := danger && firstDayShabbat
abbrev permittedOnShabbat (rabbaDecree carryRisk : Bool) : Bool := !(rabbaDecree && carryRisk)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 33).take 1 = ["רבה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 6 = ["התקינו", "שיהא", "כל", "אחד", "ואחד", "נוטל"]) ∧
    (takesAtHome d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 4 = ["גזרה", "שמא", "יטלנו", "בידו"]) ∧
    (permittedOnShabbat true c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LulavCarriedOnShabbat
