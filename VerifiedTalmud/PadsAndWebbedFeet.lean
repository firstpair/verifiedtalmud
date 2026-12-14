import VerifiedTalmud.Catalog
/-! 45a:4–5. The flags say the foot has many pads, or none. Either is a blemish. The first flag says the toes are webbed, the second that the hoof is split. Once webbed it is a blemish even if split. Rabbi Elazar in the same paragraph is the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.PadsAndWebbedFeet
open Catalog

def paragraph4 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "כא,", "יט)", "שבר", "רגל", "אין", "לי", "אלא", "שבר", "רגל", "מנין", "לרבות", "הקישן", "והעיקל", "והקילבן", "ת\"ל", "או", "שבר", "רגל", "תנא", "בעל", "הקיפין", "והשופנר", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "בעל", "הפיקין", "שיש", "לו", "כסתות", "הרבה", "שופנר", "שאין", "לו", "כסתות", "כל", "עיקר:"]
def paragraph5 : List String := ["פיקה", "יוצא", "מגודלו", "ועקיבו", "יוצא", "לאחוריו:", "א\"ר", "אלעזר", "שוקו", "יוצא", "באמצע", "רגלו:", "פרסותיו", "רחבות", "כשל", "אווז:", "אמר", "רב", "פפא", "לא", "תימא", "דטריפה", "ולא", "סדיקא", "אלא", "כיון", "דטריפה", "אע\"ג", "דסדיקא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev padsBlemish (manyPads noPads : Bool) : Bool := manyPads || noPads
abbrev gooseFoot (webbed split : Bool) : Bool := webbed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 26).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 50).take 1 = ["אלעזר"]) else
  if p = «rav-pappa» then decide ((words.drop 60).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 12 = ["בעל", "הפיקין", "שיש", "לו", "כסתות", "הרבה", "שופנר", "שאין", "לו", "כסתות", "כל", "עיקר:"]) ∧
    (padsBlemish true false = true ∧ padsBlemish false true = true ∧ padsBlemish false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 62).take 8 = ["לא", "תימא", "דטריפה", "ולא", "סדיקא", "אלא", "כיון", "דטריפה"]) ∧
    (gooseFoot a b = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PadsAndWebbedFeet
