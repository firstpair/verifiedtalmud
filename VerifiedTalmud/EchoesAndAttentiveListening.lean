import VerifiedTalmud.Catalog
/-! 27a:5–8. Compare the actual shofar with an echo alone. Set aside the disputed partial blast. For simultaneous sounds require distinct sources and the special attention associated with a cherished reading. -/
namespace Talmud.EchoesAndAttentiveListening
open Catalog

def paragraph5 : List String := ["ת\"ש", "התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "או", "לתוך", "הפיטס", "אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא", "אמאי", "ליפוק", "בתחילת", "תקיעה", "מקמי", "דליערבב", "קלא"]
def paragraph6 : List String := ["אלא", "תרתי", "קלי", "מחד", "גברא", "לא", "משתמעי", "מתרי", "גברי", "משתמעי"]
def paragraph7 : List String := ["ומתרי", "גברי", "מי", "משתמעי", "והא", "תניא", "בתורה", "אחד", "קורא", "ואחד", "מתרגם", "ובלבד", "שלא", "(יהו", "שנים", "קורין)", "ושנים", "מתרגמין"]
def paragraph8 : List String := ["הא", "לא", "דמיא", "אלא", "לסיפא", "בהלל", "ובמגילה", "אפילו", "עשרה", "קורין", "אלמא", "כיון", "דחביב", "יהיב", "דעתיה", "הכא", "נמי", "כיון", "דחביב", "יהיב", "דעתיה", "ושמע"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev heard (direct echoOnly : Bool) := direct && !echoOnly
abbrev distinguish (separate cherished : Bool) := separate && cherished

theorem textualCase (d : Bool) :
    ((words.drop 10).take 11 = ["אם", "קול", "שופר", "שמע", "יצא", "ואם", "קול", "הברה", "שמע", "לא", "יצא"]) ∧
    (heard d (!d) = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    ((words.drop 29).take 6 = ["תרתי", "קלי", "מחד", "גברא", "לא", "משתמעי"] ∧
     (words.drop 61).take 5 = ["בהלל", "ובמגילה", "אפילו", "עשרה", "קורין"] ∧
     (words.drop 73).take 5 = ["כיון", "דחביב", "יהיב", "דעתיה", "ושמע"]) ∧
    (distinguish true c = c ∧ distinguish false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EchoesAndAttentiveListening
