import VerifiedTalmud.Catalog
/-! 141a:2–4. A true flag is the matter of inheritance and a false flag the matter of comfort. The answer follows the statement cited from Rabbi Yoḥanan. The flags mark a first birth and a daughter. Shmuel explains the Mishnah by a woman giving birth for the first time. -/
namespace Talmud.DaughterFirstSign
open Catalog

def paragraph2 : List String := ["האומר", "אם", "ילדה", "אשתי", "זכר", "וכו':", "למימרא", "דבת", "עדיפא", "ליה", "מבן", "והא", "אמר", "ר'", "יוחנן", "משום", "רשב\"י", "כל", "שאינו", "מניח", "בן", "ליורשו", "הקב\"ה", "מלא", "עליו", "עברה", "שנאמר", "(במדבר", "כז,", "ח)", "והעברתם", "את", "נחלתו", "לבתו", "ואין", "העברה", "אלא", "עברה", "שנאמר", "(צפניה", "א,", "טו)", "יום", "עברה", "היום", "ההוא"]
def paragraph3 : List String := ["לענין", "ירושה", "בן", "עדיף", "ליה", "לענין", "הרווחה", "בתו", "עדיפא", "ליה"]
def paragraph4 : List String := ["ושמואל", "אמר", "הכא", "במבכרת", "עסקינן", "וכדרב", "חסדא", "דאמר", "רב", "חסדא", "בת", "תחלה", "סימן", "יפה", "לבנים", "איכא", "דאמרי", "דמרביא", "לאחהא", "ואיכא", "דאמרי", "דלא", "שלטא", "ביה", "עינא", "בישא", "אמר", "רב", "חסדא", "ולדידי", "בנתן", "עדיפן", "לי", "מבני"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev prefersSon (inheritance : Bool) := inheritance
abbrev goodSign (firstborn daughter : Bool) := firstborn && daughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 56).take 1 = ["ושמואל"]) else
  if p = «rav-chisda» then decide ((words.drop 62).take 1 = ["חסדא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 46).take 10 = ["לענין", "ירושה", "בן", "עדיף", "ליה", "לענין", "הרווחה", "בתו", "עדיפא", "ליה"]) ∧
    (prefersSon i = false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 58).take 3 = ["הכא", "במבכרת", "עסקינן"] ∧
     (words.drop 66).take 5 = ["בת", "תחלה", "סימן", "יפה", "לבנים"]) ∧
    (goodSign f d = true ↔ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.DaughterFirstSign
