import VerifiedTalmud.Catalog
/-! 37a:3–5. Use completed months from release for the captive under discussion. Compare the three-month delay with immediate eligibility under this report. Isolate the challenge to foreknowledge in the release example. Neither a plan nor notice is supplied in the unexpected case. -/
namespace Talmud.SheshetAndTheThreeMonthQuestion
open Catalog

def paragraph3 : List String := ["ורמי", "שבויה", "אשבויה", "דתניא", "הגיורת", "והשבויה", "והשפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "יתירות", "על", "בנות", "ג'", "שנים", "ויום", "אחד", "צריכות", "להמתין", "ג'", "חדשים", "דברי", "ר'", "יהודה", "ר'", "יוסי", "מתיר", "ליארס", "ולינשא", "מיד", "אשתיק"]
def paragraph4 : List String := ["א\"ל", "מידי", "שמיע", "לך", "בהא", "אמר", "ליה", "הכי", "אמר", "רב", "ששת", "שראוה", "שנבעלה", "א\"ה", "מאי", "טעמא", "דר'", "יוסי", "אמר", "רבה", "קסבר", "ר'", "יוסי", "אשה", "מזנה", "משמשת", "במוך", "שלא", "תתעבר"]
def paragraph5 : List String := ["בשלמא", "גיורת", "כיון", "דדעתה", "לאיגיורי", "מנטרא", "נפשה", "שבויה", "נמי", "דלא", "ידעה", "היכא", "ממטו", "לה", "שפחה", "נמי", "דשמעה", "מפי", "מרה", "אלא", "יוצאה", "בשן", "ועין", "מאי", "איכא", "למימר"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev waitMonths (teacher : Person) (observed : Bool) : Nat := if teacher = «rabbi-yehudah-b-ilai» && observed then 3 else 0
abbrev anticipation (planned informed : Bool) := planned || informed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 24).take 2 = ["ר'", "יוסי"]) else
  if p = «rav-sheshet» then decide ((words.drop 40).take 2 = ["רב", "ששת"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 50).take 1 = ["רבה"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 7 = ["צריכות", "להמתין", "ג'", "חדשים", "דברי", "ר'", "יהודה"] ∧
     (words.drop 24).take 6 = ["ר'", "יוסי", "מתיר", "ליארס", "ולינשא", "מיד"] ∧
     (words.drop 39).take 5 = ["אמר", "רב", "ששת", "שראוה", "שנבעלה"]) ∧
    ((waitMonths «rabbi-yose-b-chalafta» true ≤ m ∧ m < waitMonths «rabbi-yehudah-b-ilai» true) ↔ m < 3) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [waitMonths,h]

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 49).take 5 = ["אמר", "רבה", "קסבר", "ר'", "יוסי"] ∧
     (words.drop 74).take 12 = ["שפחה", "נמי", "דשמעה", "מפי", "מרה", "אלא", "יוצאה", "בשן", "ועין", "מאי", "איכא", "למימר"]) ∧
    (anticipation false false = false ∧ anticipation p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SheshetAndTheThreeMonthQuestion
