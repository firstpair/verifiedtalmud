import VerifiedTalmud.Catalog
/-! 28a:12–15. Compare the stated familiarity and awe grounds with the further rationale for accepting childhood recognition of a brother’s handwriting. Condition the inference on the application of Yehoshua ben Levi’s rule, leaving the following challenge open. -/
namespace Talmud.ChildhoodRecognitionAndSchoolAttendance
open Catalog

def paragraph12 : List String := ["וצריכא", "דאי", "אשמעינן", "אביו", "משום", "דשכיח", "גביה", "אבל", "רבו", "לא", "ואי", "אשמעינן", "רבו", "משום", "דאית", "ליה", "אימתיה", "דרביה", "אבל", "אביו", "לא"]
def paragraph13 : List String := ["ואי", "אשמעינן", "הני", "תרתי", "אביו", "דשכיח", "גביה", "ורבו", "דאית", "ליה", "אימתיה", "אבל", "אחיו", "דלית", "ליה", "לא", "הא", "ולא", "הא", "אימא", "לא", "קמ\"ל", "כיון", "דקיום", "שטרות", "מדרבנן", "הימנוהו", "רבנן", "בדרבנן:"]
def paragraph14 : List String := ["זכור", "הייתי", "בפלונית", "שיצאה", "בהינומא", "וראשה", "פרוע:", "מאי", "טעמא", "כיון", "דרוב", "נשים", "בתולות", "נישאות", "גלוי", "מלתא", "בעלמא", "הוא:"]
def paragraph15 : List String := ["ושהיה", "איש", "פלוני", "יוצא", "מבית", "הספר", "לטבול", "לאכול", "בתרומה:", "ודלמא", "עבד", "כהן", "הוא", "מסייע", "ליה", "לר'", "יהושע", "בן", "לוי", "דאמר", "ר'", "יהושע", "בן", "לוי", "אסור", "לאדם", "שילמד", "את", "עבדו", "תורה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev signatureGround (familiar awe rabbinic : Bool) := familiar || awe || rabbinic
abbrev schoolInference (school teruma excludesServant : Bool) := school && teruma && excludesServant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 84).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 25).take 7 = ["אביו", "דשכיח", "גביה", "ורבו", "דאית", "ליה", "אימתיה"] ∧
     (words.drop 32).take 8 = ["אבל", "אחיו", "דלית", "ליה", "לא", "הא", "ולא", "הא"] ∧
     (words.drop 43).take 4 = ["כיון", "דקיום", "שטרות", "מדרבנן"]) ∧
    (signatureGround f a true ≠ signatureGround f a false ↔ f = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (s e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 71).take 6 = ["יוצא", "מבית", "הספר", "לטבול", "לאכול", "בתרומה:"] ∧
     (words.drop 92).take 6 = ["אסור", "לאדם", "שילמד", "את", "עבדו", "תורה"]) ∧
    (schoolInference s true e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.ChildhoodRecognitionAndSchoolAttendance
