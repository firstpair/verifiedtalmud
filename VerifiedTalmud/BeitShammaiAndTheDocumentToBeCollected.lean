import VerifiedTalmud.Catalog
/-! 81a:5–8. The first flag marks the view of Beit Shammai, the second that she drinks the bitter water. Beit Shammai give her the ketubah without drinking; for Beit Hillel she takes it only if she drinks, which she cannot once the husband is dead. The flags mark Beit Shammai’s view and a document that stands to be collected. Beit Shammai hold that such a document is treated as already collected, so the doubt does not take money from the heirs’ possession. Beit Shammai have no catalog entry. -/
namespace Talmud.BeitShammaiAndTheDocumentToBeCollected
open Catalog

def paragraph5 : List String := ["דתנן", "מתו", "בעליהן", "עד", "שלא", "שתו", "בש\"א", "נוטלות", "כתובה", "ולא", "שותות", "ובה\"א", "או", "שותות", "או", "לא", "נוטלות", "כתובה"]
def paragraph6 : List String := ["או", "שותות", "(במדבר", "ה,", "טו)", "והביא", "האיש", "את", "אשתו", "אל", "הכהן", "אמר", "רחמנא", "וליכא", "אלא", "מתוך", "שלא", "שותות", "לא", "נוטלות", "כתובה"]
def paragraph7 : List String := ["בית", "שמאי", "אומרים", "נוטלות", "כתובה", "ולא", "שותות", "ואמאי", "ספיקא", "הוא", "ספק", "זנאי", "ספק", "לא", "זנאי", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי"]
def paragraph8 : List String := ["קסברי", "בית", "שמאי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev takesKetubah (shammaiView drinks : Bool) := shammaiView || drinks
abbrev asCollected (shammaiView standsToBeCollected : Bool) := shammaiView && standsToBeCollected

theorem textualCase (d : Bool) :
    ((words.drop 7).take 4 = ["נוטלות", "כתובה", "ולא", "שותות"]) ∧
    (takesKetubah true d = true ∧ takesKetubah false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    ((words.drop 62).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"]) ∧
    (asCollected true true = true ∧ asCollected false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BeitShammaiAndTheDocumentToBeCollected
