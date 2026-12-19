import VerifiedTalmud.Catalog
/-! 111b:11–15. In Rava’s attribution the daytime payment rule covers all four cases. The verse about keeping wages overnight includes hiring a neighbor’s animal or implement by the phrase “with you.” The resident worker differs on this second clause in the stated reading. Model only the distinctions offered for the two textual exclusions. In withholding wages there was prior labor, whereas in the taking case the property had reached the injured party’s hands. Neither case exhibits the other’s feature. -/
namespace Talmud.HireOfPropertyAndTheWageClauses
open Catalog

def paragraph11 : List String := ["ותנא", "דידן", "מה", "נפשך", "אי", "יליף", "שכיר", "שכיר", "אפילו", "גר", "תושב", "נמי", "אי", "לא", "יליף", "שכיר", "שכיר", "בהמה", "וכלים", "מנא", "ליה"]
def paragraph12 : List String := ["לעולם", "לא", "יליף", "שכיר", "שכיר", "ושאני", "התם", "דאמר", "קרא", "ולא", "תלין", "פעולת", "שכיר", "אתך", "עד", "בקר", "כל", "שפעולתו", "אתך", "אי", "הכי", "אפילו", "גר", "תושב", "נמי", "אמר", "קרא", "רעך", "רעך", "ולא", "גר", "תושב"]
def paragraph13 : List String := ["אי", "הכי", "אפילו", "בהמה", "וכלים", "נמי", "הא", "כתיב", "אתך", "מה", "ראית", "לרבות", "בהמה", "וכלים", "ולהוציא", "גר", "תושב", "מסתברא", "בהמה", "וכלים", "הוה", "ליה", "לרבות", "שכן", "ישנן", "בכלל", "ממון", "רעך", "גר", "תושב", "אינו", "בכלל", "ממון", "רעך"]
def paragraph14 : List String := ["ות\"ק", "דמאחיך", "האי", "רעך", "מאי", "עבדי", "ליה", "ההוא", "מיבעי", "ליה", "לכדתניא", "רעך", "ולא", "עמלקי", "עמלקי", "מאחיך", "נפקא"]
def paragraph15 : List String := ["חד", "למשרא", "עושקו", "וחד", "למשרא", "גזלו", "וצריכי", "דאי", "אשמעינן", "גזלו", "משום", "דלא", "טרח", "ביה", "אבל", "עושקו", "דטרח", "גביה", "אימא", "לא", "ואי", "אשמעינן", "עושקו", "משום", "דלא", "אתא", "לידיה", "אבל", "גזלו", "דאתא", "לידיה", "אימא", "לא", "צריכא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context111bp5 : List String := ["אמר", "רבא", "האי", "תנא", "תנא", "דבי", "ר'", "ישמעאל", "הוא", "דתנא", "דבי", "ר'", "ישמעאל", "אחד", "שכר", "אדם", "ואחד", "שכר", "בהמה", "ואחד", "שכר", "כלים", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ומשום", "לא", "תלין", "גר", "תושב", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ואין", "בו", "משום", "בל", "תלין"]
inductive Subject where
  | worker | animal | implement | resident
  deriving DecidableEq
def timing (s : Subject) := (true, s != .resident)
def factors (withheld : Bool) := (withheld, !withheld)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context111bp5.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context111bp5.drop 5).take 3 = ["דבי", "ר'", "ישמעאל"]) else
  false

theorem textualCase (s : Subject) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 4 = ["בהמה", "וכלים", "מנא", "ליה"] ∧
     (words.drop 37).take 3 = ["כל", "שפעולתו", "אתך"] ∧
     (words.drop 76).take 5 = ["שכן", "ישנן", "בכלל", "ממון", "רעך"]) ∧
    ((timing s).1 = true ∧ ((timing s).2 = false ↔ s = .resident)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w : Bool) :
    ((words.drop 89).take 5 = ["האי", "רעך", "מאי", "עבדי", "ליה"] ∧
     (words.drop 104).take 6 = ["חד", "למשרא", "עושקו", "וחד", "למשרא", "גזלו"] ∧
     (words.drop 115).take 3 = ["דלא", "טרח", "ביה"] ∧
     (words.drop 128).take 3 = ["דלא", "אתא", "לידיה"]) ∧
    ((factors w).1 ≠ (factors w).2 ∧ (factors w).1 = (factors (!w)).2) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HireOfPropertyAndTheWageClauses
