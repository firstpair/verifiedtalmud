import VerifiedTalmud.Catalog
/-! 30a:5, 30a:6–7, 30a:8, 30a:11. Model the negative condition after the deadline. The availability of an excuse matters only if appeasement failed and failure is treated as unavoidable. The test leaves that factual assessment open. Assume continued eligibility while life is presumed. On known death, the loan made before a court supplies an independent ground to continue. Record Rav’s regular recipients, Shmuel’s acquisition by another and Ulla’s reading through Rabbi Yosei as alternative explanations. Test the sufficiency of the proposed routes without attributing their union to any one teacher. For any of the three recipients, while life is presumed the question of heirs and court authorization cannot change this part of the rule. Pricing is an additional issue. -/
namespace Talmud.FailedAppeasementAndTheOutstandingLoan
open Catalog

def paragraph5 : List String := ["הא", "כמאן", "דאמר", "יש", "אונס", "בגיטין", "הא", "כמאן", "דאמר", "אין", "אונס", "בגיטין:"]
def paragraph6 : List String := ["מתני׳", "המלוה", "מעות", "את", "הכהן", "ואת", "הלוי", "ואת", "העני", "להיות", "מפריש", "עליהן", "מחלקן", "מפריש", "עליהן", "בחזקת", "שהן", "קיימין", "ואינו", "חושש", "שמא", "מת", "הכהן", "או", "הלוי", "או", "העשיר", "העני"]
def paragraph7 : List String := ["מתו", "צריך", "ליטול", "רשות", "מן", "היורשים", "אם", "הלוון", "בפני", "ב\"ד", "אינו", "צריך", "ליטול", "רשות", "מן", "היורשין:"]
def paragraph8 : List String := ["גמ׳", "ואף", "על", "גב", "דלא", "אתו", "לידיה"]
def paragraph11 : List String := ["ת\"ר", "המלוה", "מעות", "את", "הכהן", "ואת", "הלוי", "ואת", "העני", "להיות", "מפריש", "עליהן", "מחלקן", "מפריש", "עליהן", "בחזקת", "שהן", "קיימין"]
def context30ap3 : List String := ["ההוא", "דאמר", "להו", "אי", "לא", "פייסנא", "לה", "עד", "תלתין", "יומין", "ליהוי", "גיטא", "אזל", "פייסה", "ולא", "איפייסא", "אמר", "רב", "יוסף", "מי", "יהיב", "לה", "תרקבא", "דדינרי", "ולא", "איפייסא"]
def context30ap9 : List String := ["אמר", "רב", "במכרי", "כהונה", "ולויה", "ושמואל", "אמר", "במזכה", "להם", "ע\"י", "אחרים", "עולא", "אמר", "הא", "מני", "ר'", "יוסי", "היא", "דאמר", "עשו", "את", "שאינו", "זוכה", "כזוכה"]
def context30ap4 : List String := ["איכא", "דאמרי", "אמר", "רב", "יוסף", "מידי", "תרקבא", "דדינרי", "בעי", "למיתב", "לה", "הא", "פייסה", "ולא", "איפייסא"]
def context30ap12 : List String := ["ופוסק", "עמהן", "כשער", "הזול", "ואין", "בו", "משום", "רבית", "ואין", "שביעית", "משמטתו"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph11

def triggered (unfulfilled unavoidable excuse : Bool) := unfulfilled && !(unavoidable && excuse)
def authority (dead court heirs : Bool) := !dead || court || heirs
def acquire (regular proxy deem : Bool) := regular || proxy || deem

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context30ap3.drop 16).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rav» then decide ((context30ap9.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context30ap9.drop 5).take 2 = ["ושמואל", "אמר"]) else
  if p = «ulla» then decide ((context30ap9.drop 11).take 2 = ["עולא", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context30ap9.drop 16).take 2 = ["יוסי", "היא"]) else
  false

theorem versions (failed forced : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (context30ap4.drop 11).take 4 = ["הא", "פייסה", "ולא", "איפייסא"] ∧
     (words.drop 0).take 6 = ["הא", "כמאן", "דאמר", "יש", "אונס", "בגיטין"] ∧
     (words.drop 6).take 6 = ["הא", "כמאן", "דאמר", "אין", "אונס", "בגיטין:"]) ∧
    (triggered failed forced true ≠ triggered failed forced false ↔ failed = true ∧ forced = true) := by
  refine ⟨by decide, ?_⟩
  cases failed <;> cases forced <;> decide

theorem heirs (d c : Bool) :
    ((words.drop 27).take 3 = ["בחזקת", "שהן", "קיימין"] ∧
     (words.drop 40).take 12 = ["מתו", "צריך", "ליטול", "רשות", "מן", "היורשים", "אם", "הלוון", "בפני", "ב\"ד", "אינו", "צריך"]) ∧
    (authority d c true ≠ authority d c false ↔ d = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem possession (r p d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 57).take 6 = ["ואף", "על", "גב", "דלא", "אתו", "לידיה"]) ∧
    (acquire r p d = false ↔ r = false ∧ p = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> cases d <;> decide

theorem renewedTeaching (c h : Bool) :
    ((context30ap12.drop 0).take 4 = ["ופוסק", "עמהן", "כשער", "הזול"] ∧
     (words.drop 64).take 8 = ["המלוה", "מעות", "את", "הכהן", "ואת", "הלוי", "ואת", "העני"] ∧
     (words.drop 76).take 5 = ["מפריש", "עליהן", "בחזקת", "שהן", "קיימין"]) ∧
    (authority false c h = authority false false false ∧ authority false c h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.FailedAppeasementAndTheOutstandingLoan
