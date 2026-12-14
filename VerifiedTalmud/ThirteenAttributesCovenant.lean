import VerifiedTalmud.Catalog
/-! 17b:5–7. The first flag marks sin, the second that they perform the order of prayer shown to Moses; after sin, forgiveness follows the recitation. A covenant was made with the thirteen attributes: when they are mentioned (second input) they are answered. The number thirteen comes from the passage. -/
namespace Talmud.ThirteenAttributesCovenant
open Catalog

def paragraph5 : List String := ["ויעבור", "ה'", "על", "פניו", "ויקרא", "א\"ר", "יוחנן", "אלמלא", "מקרא", "כתוב", "אי", "אפשר", "לאומרו", "מלמד", "שנתעטף", "הקב\"ה", "כשליח", "צבור", "והראה", "לו", "למשה", "סדר", "תפלה", "אמר", "לו", "כל", "זמן", "שישראל", "חוטאין", "יעשו", "לפני", "כסדר", "הזה", "ואני", "מוחל", "להם"]
def paragraph6 : List String := ["ה'", "ה'", "אני", "הוא", "קודם", "שיחטא", "האדם", "ואני", "הוא", "לאחר", "שיחטא", "האדם", "ויעשה", "תשובה", "אל", "רחום", "וחנון"]
def paragraph7 : List String := ["אמר", "רב", "יהודה", "ברית", "כרותה", "לי\"ג", "מדות", "שאינן", "חוזרות", "ריקם", "שנאמר", "(שמות", "לד,", "י)", "הנה", "אנכי", "כורת", "ברית"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev forgiven (sinned recitedOrder : Bool) := !sinned || recitedOrder
abbrev answered (attributes : Nat) (mentioned : Bool) : Bool := mentioned && attributes == 13

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["א\"ר", "יוחנן", "אלמלא"]) else
  if p = «moses» then decide ((words.drop 20).take 3 = ["למשה", "סדר", "תפלה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 53).take 4 = ["אמר", "רב", "יהודה", "ברית"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 25).take 11 = ["כל", "זמן", "שישראל", "חוטאין", "יעשו", "לפני", "כסדר", "הזה", "ואני", "מוחל", "להם"]) ∧
    (forgiven true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 60).take 3 = ["שאינן", "חוזרות", "ריקם"]) ∧
    (answered 13 m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThirteenAttributesCovenant
