import VerifiedTalmud.Catalog
/-! 117a:9–10. The verse names it “its fat, the tail.” The flag marks a qualified name. The school’s teaching reads the verse as assigning blood to atonement and excluding misuse. -/
namespace Talmud.TailFatAndBloodMisuse
open Catalog

def paragraph9 : List String := ["רב", "אשי", "אמר", "(ויקרא", "ג,", "ט)", "חלבו", "האליה", "איקראי", "חלב", "סתמא", "לא", "איקראי", "אלא", "מעתה", "לא", "ימעלו", "בה", "אלא", "מחוורתא", "כדרב", "זביד:"]
def paragraph10 : List String := ["משא\"כ", "בדם:", "מנה\"מ", "אמר", "עולא", "דאמר", "קרא", "(ויקרא", "יז,", "יא)", "לכם", "שלכם", "יהא", "דבי", "רבי", "ישמעאל", "תנא", "(ויקרא", "יז,", "יא)", "לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]

def words : List String := paragraph9 ++ paragraph10
abbrev plainFat (qualified : Bool) := !qualified
abbrev misuse (forAtonement : Bool) := !forAtonement

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «rav-zevid» then decide ((words.drop 21).take 1 = ["זביד:"]) else
  if p = «ulla» then decide ((words.drop 26).take 1 = ["עולא"]) else
  false

theorem textualCase (q : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 6).take 7 = ["חלבו", "האליה", "איקראי", "חלב", "סתמא", "לא", "איקראי"]) ∧
    (plainFat q = true ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 42).take 5 = ["לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]) ∧
    (misuse a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TailFatAndBloodMisuse
