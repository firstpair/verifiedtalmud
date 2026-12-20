import VerifiedTalmud.Catalog
/-! 15a:19, 15a:20–22, 15a:25. Compare the half and full schedules on an even positive loss. They give distinct burdens, so either the initial lack of warning or full payment might have been offered as a special rationale. Rav Pappa treats the payment as restitution and Rav Huna son of Rav Yehoshua as a fine. An admission distinguishes the schedules only under the latter view. Rabbi Yosei HaGelili’s half ransom complicates the list of possible omissions. The next page permits payment on admission but proposes to read the animal as already forewarned. In that case both positions predict payment. -/
namespace Talmud.HalfDamagesAndVoluntaryAdmission
open Catalog

def paragraph19 : List String := ["וצריכא", "דאי", "אשמעינן", "תם", "משום", "דאכתי", "לא", "אייעד", "אבל", "מועד", "אימא", "לא", "ואי", "אשמעינן", "מועד", "משום", "דקא", "משלם", "כוליה", "אבל", "תם", "אימא", "לא", "צריכא"]
def paragraph20 : List String := ["ת\"ש", "מה", "בין", "תם", "למועד", "שהתם", "משלם", "חצי", "נזק", "מגופו", "ומועד", "משלם", "נזק", "שלם", "מן", "העלייה"]
def paragraph21 : List String := ["ואם", "איתא", "ליתני", "נמי", "הא", "תם", "אינו", "משלם", "ע\"פ", "עצמו", "מועד", "משלם", "ע\"פ", "עצמו"]
def paragraph22 : List String := ["תנא", "ושייר", "מאי", "שייר", "דהאי", "שייר"]
def paragraph25 : List String := ["ת\"ש"]
def context15ap12 : List String := ["אתמר", "פלגא", "נזקא", "רב", "פפא", "אמר", "ממונא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "קנסא"]
def context15ap24 : List String := ["אי", "משום", "חצי", "כופר", "לאו", "שיורא", "הוא", "הא", "מני", "רבי", "יוסי", "הגלילי", "היא", "דאמר", "תם", "משלם", "חצי", "כופר"]
def context15ap18 : List String := ["חדא", "בתם", "וחדא", "במועד"]
def context15bp1 : List String := ["המית", "שורי", "את", "פלוני", "או", "שורו", "של", "פלוני", "הרי", "זה", "משלם", "על", "פי", "עצמו"]
def context15bp3 : List String := ["לא", "במועד", "אבל", "תם", "מאי", "הכי", "נמי", "דאין", "משלם", "על", "פי", "עצמו", "אי", "הכי", "אדתני", "סיפא", "המית", "שורי", "את", "עבדו", "של", "פלוני", "אין", "משלם", "על", "פי", "עצמו", "לפלוג", "וליתני", "בדידיה"]
def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph25

def payUnits (warned : Bool) (half : Nat) := if warned then 2*half else half
def onAdmission (warned fine : Bool) := warned || !fine

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context15ap12.drop 3).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context15ap12.drop 7).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabbi-yose-hagelili» then decide ((context15ap24.drop 9).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem bothCases (n : Nat) :
    ((context15ap18.drop 0).take 4 = ["חדא", "בתם", "וחדא", "במועד"] ∧
     (words.drop 1).take 7 = ["דאי", "אשמעינן", "תם", "משום", "דאכתי", "לא", "אייעד"] ∧
     (words.drop 15).take 4 = ["משום", "דקא", "משלם", "כוליה"]) ∧
    (0 < n → payUnits false n < payUnits true n ∧ payUnits true n = 2 * payUnits false n) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [payUnits] <;> omega

theorem omission (fine : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 29).take 5 = ["שהתם", "משלם", "חצי", "נזק", "מגופו"] ∧
     (words.drop 45).take 5 = ["תם", "אינו", "משלם", "ע\"פ", "עצמו"] ∧
     (words.drop 54).take 6 = ["תנא", "ושייר", "מאי", "שייר", "דהאי", "שייר"]) ∧
    ((onAdmission true fine ≠ onAdmission false fine ↔ fine = true)) := by
  refine ⟨by decide, ?_⟩
  cases fine <;> decide

theorem nextProof (fine : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context15bp1.drop 8).take 6 = ["הרי", "זה", "משלם", "על", "פי", "עצמו"] ∧
     (context15bp3.drop 0).take 2 = ["לא", "במועד"] ∧
     (words.drop 60).take 1 = ["ת\"ש"]) ∧
    (onAdmission true fine = true ∧ (onAdmission false fine = false ↔ fine = true)) := by
  refine ⟨by decide, ?_⟩
  cases fine <;> decide

end Talmud.HalfDamagesAndVoluntaryAdmission
