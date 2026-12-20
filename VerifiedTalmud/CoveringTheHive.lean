import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36a:19. In the winter case raised by Rav Ukva of Meishan before Rav Ashi, distinguish prior intention to use the reserved honey from present intention to trap. The first condition cannot cancel the second. The discussion contrasts Rabbi Yehuda and Rabbi Shimon. Abaye and Rava point to inevitable capture even without intention. Model the amended instruction as leaving an exit so that covering for the honey does not make a trap. -/
namespace Talmud.CoveringTheHive
open Catalog

def words : List String := ["הכי", "קאמר", "אע\"פ", "שחשב", "עליהן", "ובלבד", "שלא", "יתכוין", "לצוד"]
def context36ap17 : List String := ["אמר", "ליה", "רב", "עוקבא", "ממישן", "לרב", "אשי", "התינח", "בימות", "החמה", "דאיכא", "דבש", "בימות", "הגשמים", "מאי", "איכא", "למימר", "לא", "נצרכא", "אלא", "לאותן", "שתי", "חלות", "אותן", "שתי", "חלות", "מוקצות", "הן", "הכא", "במאי", "עסקינן", "שחשב", "עליהם"]
def context36ap20 : List String := ["במאי", "אוקימתא", "כרבי", "יהודה", "דאית", "ליה", "מוקצה", "אימא", "סיפא", "ובלבד", "שלא", "יתכוין", "לצוד", "אתאן", "לרבי", "שמעון", "דאמר", "דבר", "שאין", "מתכוין", "מותר"]
def context36ap21 : List String := ["ותסברא", "דרבי", "שמעון", "והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מודה", "רבי", "שמעון", "בפסיק", "רישיה", "ולא", "ימות"]
def context36ap16 : List String := ["תא", "שמע", "פורסין", "מחצלת", "על", "גבי", "כורת", "דבורים", "בשבת", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "ובלבד", "שלא", "יתכוין", "לצוד", "התם", "נמי", "דאיכא", "דבש"]
def context36ap22 : List String := ["לעולם", "כולה", "רבי", "יהודה", "היא", "והכא", "במאי", "עסקינן", "דאית", "ביה", "כוי", "ולא", "תימא", "לרבי", "יהודה", "ובלבד", "שלא", "יתכוין", "לצוד"]
def context36bp1 : List String := ["אלא", "אימא", "ובלבד", "שלא", "יעשנה", "מצודה", "פשיטא", "מהו", "דתימא", "במינו", "נצוד", "אסור", "שלא", "במינו", "נצוד", "מותר", "קמ\"ל"]


def firstTest (designated meansTrap : Bool) := designated && !meansTrap
def vented (designated meansTrap openExit : Bool) := firstTest designated meansTrap && openExit

def inPassage (p : Person) : Bool :=
  if p = «rav-ukva-of-meishan» then decide ((context36ap17.drop 2).take 3 = ["רב", "עוקבא", "ממישן"]) else
  if p = «rav-ashi» then decide ((context36ap17.drop 5).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context36ap20.drop 2).take 2 = ["כרבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context36ap20.drop 14).take 2 = ["לרבי", "שמעון"]) else
  if p = «abaye» then decide ((context36ap21.drop 4).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context36ap21.drop 5).take 1 = ["ורבא"]) else
  false

theorem honey (trap : Bool) :
    (inPassage «rav-ukva-of-meishan» = true ∧
     inPassage «rav-ashi» = true ∧
     (context36ap16.drop 2).take 6 = ["פורסין", "מחצלת", "על", "גבי", "כורת", "דבורים"] ∧
     (words.drop 2).take 7 = ["אע\"פ", "שחשב", "עליהן", "ובלבד", "שלא", "יתכוין", "לצוד"]) ∧
    (firstTest true trap = true ↔ trap = false) := by
  refine ⟨by decide, ?_⟩
  cases trap <;> decide

theorem openings (wanted trap exitOpen : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context36ap22.drop 8).take 3 = ["דאית", "ביה", "כוי"] ∧
     (context36bp1.drop 2).take 4 = ["ובלבד", "שלא", "יעשנה", "מצודה"] ∧
     (words.drop 5).take 4 = ["ובלבד", "שלא", "יתכוין", "לצוד"]) ∧
    (firstTest wanted trap ≠ vented wanted trap exitOpen ↔ wanted = true ∧ trap = false ∧ exitOpen = false) := by
  refine ⟨by decide, ?_⟩
  cases wanted <;> cases trap <;> cases exitOpen <;> decide

end Talmud.CoveringTheHive
