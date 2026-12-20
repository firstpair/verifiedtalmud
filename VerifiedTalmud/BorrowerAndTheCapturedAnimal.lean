import VerifiedTalmud.Catalog
/-! 94b:17–18, 94b:19–20, 94b:21, 94b:22. Classify the examples as the objection does. Limiting liability to foreseeable accidents would leave precisely capture unaccounted for. Use the shared examples of breakage and death. Their inclusion brings liability for a borrower but exemption in the parallel paid-custodian rule, so merely matching lists does not transport liability. Applying the inclusive reading to the ordinary borrower makes all three events chargeable. Only capture is added to the original pair. The objection distinguishes requiring both events from accepting either alone. Rabbi Yonatan and Rabbi Yoshiya differ about when explicit separation is needed. The next side offers independent reasoning from partial and total loss. -/
namespace Talmud.BorrowerAndTheCapturedAnimal
open Catalog

def paragraph17 : List String := ["והשואל", "משלם", "את", "הכל", "בשלמא", "שבורה", "ומתה", "דכתיב", "(שמות", "כב,", "יג)", "וכי", "ישאל", "איש", "מעם", "רעהו", "ונשבר", "או", "מת", "אלא", "שבויה", "בשואל", "מנא", "לן"]
def paragraph18 : List String := ["וכי", "תימא", "נילף", "משבורה", "ומתה", "מה", "לשבורה", "ומתה", "שכן", "אונסא", "דסליק", "אדעתא", "הוא", "תאמר", "בשבויה", "שכן", "אונסא", "דלא", "סליק", "אדעתא", "הוא"]
def paragraph19 : List String := ["אלא", "נאמרה", "שבורה", "ומתה", "בשואל", "ונאמרה", "שבורה", "ומתה", "בשומר", "שכר", "מה", "להלן", "שבויה", "עמו", "אף", "כאן", "שבויה", "עמו"]
def paragraph20 : List String := ["איכא", "למיפרך", "מה", "לשומר", "שכר", "שכן", "לפטור", "תאמר", "בשואל", "שכן", "לחיוב"]
def paragraph21 : List String := ["אלא", "כר'", "נתן", "דתניא", "ר'", "נתן", "אומר", "או", "לרבות", "שבויה"]
def paragraph22 : List String := ["האי", "או", "מיבעיא", "ליה", "לחלק", "דסד\"א", "עד", "דמיתברא", "ומתה", "לא", "מחייב", "קמ\"ל"]
def context94bp23 : List String := ["הניחא", "לר'", "יונתן", "אלא", "לר'", "יאשיה", "מאי", "איכא", "למימר"]
def context95ap2 : List String := ["אפילו", "תימא", "ר'", "יאשיה", "לחלק", "הכא", "לא", "צריך", "מ\"ט", "סברא", "הוא", "מה", "לי", "קטלה", "כולה", "מה", "לי", "קטלה", "פלגא"]
def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22

inductive Accident where
  | breakage | death | capture
  deriving DecidableEq
def anticipated (a : Accident) := decide (a ≠ .capture)
def exampleDuty (borrowed : Bool) (a : Accident) := borrowed && anticipated a
def withCapture (a : Accident) := exampleDuty true a || decide (a = .capture)
def paired (both broke died : Bool) := if both then broke && died else broke || died

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 78).take 3 = ["ר'", "נתן", "אומר"]) else
  if p = «rabbi-yonatan» then decide ((context94bp23.drop 1).take 2 = ["לר'", "יונתן"]) else
  if p = «rabbi-yoshiah» then decide ((context94bp23.drop 4).take 2 = ["לר'", "יאשיה"]) else
  false

theorem exception (a : Accident) :
    ((words.drop 19).take 5 = ["אלא", "שבויה", "בשואל", "מנא", "לן"] ∧
     (words.drop 39).take 6 = ["שכן", "אונסא", "דלא", "סליק", "אדעתא", "הוא"]) ∧
    (exampleDuty true a = false ↔ a = .capture) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem direction (a : Accident) :
    ((words.drop 55).take 8 = ["מה", "להלן", "שבויה", "עמו", "אף", "כאן", "שבויה", "עמו"] ∧
     (words.drop 65).take 9 = ["מה", "לשומר", "שכר", "שכן", "לפטור", "תאמר", "בשואל", "שכן", "לחיוב"]) ∧
    (exampleDuty true a ≠ exampleDuty false a ↔ a ≠ .capture) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem inclusion (a : Accident) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 81).take 3 = ["או", "לרבות", "שבויה"]) ∧
    (withCapture a = true ∧ (withCapture a ≠ exampleDuty true a ↔ a = .capture)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem separation (broke died : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (context95ap2.drop 11).take 8 = ["מה", "לי", "קטלה", "כולה", "מה", "לי", "קטלה", "פלגא"] ∧
     (words.drop 90).take 5 = ["עד", "דמיתברא", "ומתה", "לא", "מחייב"]) ∧
    (paired true broke died ≠ paired false broke died ↔ broke ≠ died) := by
  refine ⟨by decide, ?_⟩
  cases broke <;> cases died <;> decide

end Talmud.BorrowerAndTheCapturedAnimal
