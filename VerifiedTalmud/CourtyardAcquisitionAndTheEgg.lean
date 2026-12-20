import VerifiedTalmud.Catalog
/-! 102a:4–5, 102a:21–22. For the stated owner and otherwise unclaimed deposits, compare independent title through one’s own cattle with the courtyard basis attributed to Rabbi Yosei bar Ḥanina. Only outsiders’ cattle isolate the latter basis. The first answer refers to the mother. The alternative invokes attention to the emerging egg. Use Rava’s distinction before it falls, then Rav Yehuda’s report from Rav that the mother’s continued presence can preclude acquisition even after it falls. -/
namespace Talmud.CourtyardAcquisitionAndTheEgg
open Catalog

def paragraph4 : List String := ["הזבל", "של", "בעל", "הבית", "ואין", "לשוכר", "אלא", "היוצא", "מן", "התנור", "ומן", "הכירים", "בלבד:", "במאי", "עסקינן", "אילימא", "בחצר", "דאגיר", "ליה", "לשוכר", "ותורי", "דשוכר", "אמאי", "של", "בעה\"ב", "אלא", "בחצר", "דלא", "אגירא", "לשוכר", "ותורי", "דמשכיר", "פשיטא"]
def paragraph5 : List String := ["לא", "צריכא", "בחצר", "דמשכיר", "ותורי", "דאתו", "מעלמא", "קמו", "בה"]
def paragraph21 : List String := ["אי", "הכי", "אמאי", "אסורות", "משום", "גזל", "אאמן"]
def paragraph22 : List String := ["ואיבעית", "אימא", "לעולם", "אביצים", "ומדנפיק", "רובה", "דעתיה", "עילוה"]
def context102ap6 : List String := ["מסייע", "ליה", "לר'", "יוסי", "ברבי", "חנינא", "דא\"ר", "יוסי", "ברבי", "חנינא", "חצרו", "של", "אדם", "קונה", "לו", "שלא", "מדעתו"]
def context102ap20 : List String := ["אמר", "רבא", "ביצה", "ביציאת", "רובה", "הוא", "דאיחייבה", "לה", "בשילוח", "ומיקנא", "לא", "קניא", "עד", "דנפלה", "לחצרו", "וכי", "קתני", "חייבות", "בשילוח", "מקמי", "דתיפול", "לחצירו"]
def context102ap23 : List String := ["והשתא", "דאמר", "רב", "יהודה", "אמר", "רב", "אסור", "לזכות", "בביצים", "כל", "זמן", "שהאם", "רובצת", "עליהם", "שנאמר", "(דברים", "כב,", "ז)", "שלח", "תשלח", "את", "האם", "והדר", "את", "הבנים", "תקח", "לך", "אפי'", "תימא", "דנפלה", "לה", "לחצרו", "כל", "היכא", "דאיהו", "מצי", "זכי", "ליה", "חצרו", "זכיא", "ליה", "וכל", "היכא", "דאיהו", "לא", "מצי", "זכי", "ליה", "חצרו", "נמי", "לא", "זכיא", "ליה"]
def context102ap18 : List String := ["מיתיבי", "יוני", "שובך", "ויוני", "עלייה", "חייבות", "בשילוח", "ואסורות", "בגזל", "מפני", "דרכי", "שלום"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph21 ++ paragraph22

def held (yard ownerOfGoods : Bool) := ownerOfGoods || yard
def protectedEgg (majority attention : Bool) := majority && attention
def acquired (fallen permitted : Bool) := fallen && permitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context102ap6.drop 3).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  if p = «rava» then decide ((context102ap20.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context102ap23.drop 1).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context102ap23.drop 4).take 3 = ["אמר", "רב", "אסור"]) else
  false

theorem outsideAnimals (own : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 30).take 3 = ["ותורי", "דמשכיר", "פשיטא"] ∧
     (words.drop 35).take 5 = ["בחצר", "דמשכיר", "ותורי", "דאתו", "מעלמא"]) ∧
    (held true own ≠ held false own ↔ own = false) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem protection (allowed fallen : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (context102ap18.drop 7).take 5 = ["ואסורות", "בגזל", "מפני", "דרכי", "שלום"] ∧
     (words.drop 48).take 1 = ["אאמן"] ∧
     (words.drop 51).take 6 = ["לעולם", "אביצים", "ומדנפיק", "רובה", "דעתיה", "עילוה"]) ∧
    (protectedEgg true true = true ∧ acquired false allowed = false ∧ acquired fallen false = false) := by
  refine ⟨by decide, ?_⟩
  cases allowed <;> cases fallen <;> decide

end Talmud.CourtyardAcquisitionAndTheEgg
