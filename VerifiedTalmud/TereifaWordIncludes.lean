import VerifiedTalmud.Catalog
/-! 69b:10–13. The first flag selects his reading, under which a slaughtered tereifa imparts impurity. That teaching names the slaughtered tereifa, against the inference pressed by Rav Sheizvi. -/
namespace Talmud.TereifaWordIncludes
open Catalog

def paragraph10 : List String := ["ור'", "יהודה", "מ\"ט", "קרא", "אשכח", "וקדרש", "נבלה", "טריפה", "אמר", "רבי", "יהודה", "טריפה", "למה", "נאמרה", "אם", "טריפה", "חיה", "הרי", "נבילה", "אמורה", "אם", "טריפה", "אינה", "חיה", "הרי", "היא", "בכלל", "נבילה", "אלא", "להביא", "טריפה", "ששחטה", "שמטמאה"]
def paragraph11 : List String := ["אמר", "ליה", "רב", "שיזבי", "אלא", "מעתה", "דכתיב", "(ויקרא", "ז,", "כד)", "וחלב", "נבלה", "וחלב", "טרפה"]
def paragraph12 : List String := ["התם", "נמי", "נימא", "אם", "טריפה", "חיה", "הרי", "נבילה", "אמורה", "אם", "טריפה", "אינה", "חיה", "הרי", "היא", "בכלל", "נבילה", "אלא", "להביא", "טריפה", "ששחטה", "שחלבה", "טהור", "מכלל", "דהיא", "מטמאה"]
def paragraph13 : List String := ["והאמר", "רב", "יהודה", "אמר", "רב", "ואמרי", "לה", "במתניתא", "תנא", "(ויקרא", "יא,", "לט)", "וכי", "ימות", "מן", "הבהמה", "מקצת", "בהמה", "מטמאה", "מקצת", "בהמה", "אינה", "מטמאה", "ואיזו", "זו", "זו", "טריפה", "ששחטה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev impure (yehudaReading slaughteredTereifa : Bool) := !slaughteredTereifa || yehudaReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 4 = ["אמר", "רבי", "יהודה", "טריפה"]) else
  if p = «rav-sheizvi» then decide ((words.drop 36).take 1 = ["שיזבי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 73).take 3 = ["והאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 76).take 3 = ["אמר", "רב", "ואמרי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheizvi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 4 = ["להביא", "טריפה", "ששחטה", "שמטמאה"]) ∧
    (impure y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheizvi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 92).take 4 = ["מקצת", "בהמה", "אינה", "מטמאה"]) ∧
    (impure false s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TereifaWordIncludes
