import VerifiedTalmud.Catalog
/-! 81b:1–3. It only gives good advice; the first flag marks a ruling given as advice, which does not invalidate the act. Setting the sum aside is allowed, but it breeds enmity, so divorce is required; the second flag records that setting aside is allowed. -/
namespace Talmud.KetubbaOnTheTableIsAdvice
open Catalog

def paragraph1 : List String := ["ואי", "סלקא", "דעתין", "נתנה", "כתובה", "לגבות", "מחיים", "נייחד", "לה", "שיעור", "כתובה", "והשאר", "ליזבין", "ולטעמיך", "ולותבה", "ממתני'", "לא", "יאמר", "לה", "הרי", "כתובתיך", "מונחת", "ליך", "על", "השלחן", "אלא", "כל", "נכסיו", "אחראין", "לכתובתה"]
def paragraph2 : List String := ["התם", "עצה", "טובה", "קא", "משמע", "לן", "דאי", "לא", "תימא", "הכי", "סיפא", "דקתני", "וכן", "לא", "יאמר", "אדם", "לאשתו", "הרי", "כתובתיך", "מונחת", "ליך", "על", "השלחן", "אלא", "כל", "נכסיו", "אחראין", "לכתובת", "אשתו", "אי", "בעי", "ליה", "לזבוני", "הכא", "נמי", "דלא", "מצי", "מזבין", "אלא", "עצה", "טובה", "קמשמע", "לן", "הכא", "נמי", "עצה", "טובה", "קמ\"ל"]
def paragraph3 : List String := ["אלא", "דרבי", "אבא", "קשיא", "דרבי", "אבא", "נמי", "לא", "קשיא", "משום", "איבה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev invalid (goodAdvice strictLaw : Bool) : Bool := strictLaw && !goodAdvice
abbrev mustDivorce (enmity setAsideAllowed : Bool) : Bool := enmity && setAsideAllowed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 79).take 2 = ["דרבי", "אבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 30).take 6 = ["התם", "עצה", "טובה", "קא", "משמע", "לן"]) ∧
    (invalid true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 82).take 7 = ["דרבי", "אבא", "נמי", "לא", "קשיא", "משום", "איבה"]) ∧
    (mustDivorce true a = a ∧ mustDivorce false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.KetubbaOnTheTableIsAdvice
