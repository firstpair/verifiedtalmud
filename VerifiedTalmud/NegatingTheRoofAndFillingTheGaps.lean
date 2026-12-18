import VerifiedTalmud.Catalog
/-! 15a:12–13. In the moving procedure, Rabbi Yehuda accepts moving alone and Rabbi Meir requires removal as well. The speakers are identified from 15a:11. The next mishnah considers a gap equal to the occupied width. Assume the gap is filled with fit material. -/
namespace Talmud.NegatingTheRoofAndFillingTheGaps
open Catalog

def paragraph12 : List String := ["בביטולי", "תקרה", "קא", "מיפלגי", "מר", "סבר", "בטלה", "בהכי", "ומר", "סבר", "בהכי", "לא", "בטלה:"]
def paragraph13 : List String := ["מתני׳", "המקרה", "סוכתו", "בשפודין", "או", "בארוכות", "המטה", "אם", "יש", "ריוח", "ביניהן", "כמותן", "כשרה", "החוטט", "בגדיש", "לעשות", "לו", "סוכה", "אינה", "סוכה:"]

def words : List String := paragraph12 ++ paragraph13
def context15ap11 : List String := ["הניחא", "לרב", "דאמר", "מחלוקת", "בשיש", "בהן", "ארבעה", "דר'", "מאיר", "אית", "ליה", "גזרת", "תקרה", "ורבי", "יהודה", "לית", "ליה", "גזרת", "תקרה", "אלא", "לשמואל", "דאמר", "בשאין", "בהן", "ארבעה", "מחלוקת", "אבל", "יש", "בהן", "ארבעה", "דברי", "הכל", "פסולה", "סיפא", "במאי", "פליגי"]
abbrev roof2091 (moved removed : Bool) := moved && removed
def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context15ap11.drop 7).take 2 = ["דר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context15ap11.drop 13).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 13 = ["בביטולי", "תקרה", "קא", "מיפלגי", "מר", "סבר", "בטלה", "בהכי", "ומר", "סבר", "בהכי", "לא", "בטלה:"]) ∧
    (roof2091 m r ≠ m ↔ m = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence (gap width : Nat) :
    ((words.drop 20).take 6 = ["אם", "יש", "ריוח", "ביניהן", "כמותן", "כשרה"]) ∧
    (gap = width ↔ 2 * gap = width + gap) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NegatingTheRoofAndFillingTheGaps
