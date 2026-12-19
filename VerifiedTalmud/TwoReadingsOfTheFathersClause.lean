import VerifiedTalmud.Catalog
/-! 54a:4–11. Read the baraita adduced for Rava. Transfer the marital reading to the warning and the independent maternal case back to the consequence by the verbal analogy. Record eligibility under at least one heading before counting separate grounds. For the mother who is also the father’s wife, the first reading retains only the maternal heading. Contrast the Rabbis’ literal reading about the father with its separate general and kinship headings. The subsequent discussion of Rav Yehuda distinguishes versions of its compatibility with Rabbi Yehuda. -/
namespace Talmud.TwoReadingsOfTheFathersClause
open Catalog

def paragraph4 : List String := ["עונש", "שמענו", "אזהרה", "מניין", "ת\"ל", "(ויקרא", "יח,", "ז)", "ערות", "אביך", "לא", "תגלה", "ערות", "אביך", "זו", "אשת", "אביך"]
def paragraph5 : List String := ["אתה", "אומר", "אשת", "אביך", "או", "אינו", "אלא", "ערות", "אביך", "ממש", "נאמר", "כאן", "ערות", "אביך", "לא", "תגלה", "ונאמר", "להלן", "(ויקרא", "כ,", "יא)", "ערות", "אביו", "גלה", "מה", "להלן", "באישות", "הכתוב", "מדבר", "אף", "כאן", "באישות", "הכתוב", "מדבר"]
def paragraph6 : List String := ["ומשמע", "בין", "אשת", "אביו", "שהיא", "אמו", "בין", "אשת", "אביו", "שאינה", "אמו", "אמו", "שאינה", "אשת", "אביו", "מניין", "תלמוד", "לומר", "(ויקרא", "יח,", "ז)", "ערות", "אמך", "לא", "תגלה"]
def paragraph7 : List String := ["אין", "לי", "אלא", "באזהרה", "שעשה", "הכתוב", "אמו", "שאינה", "אשת", "אביו", "כאמו", "שהיא", "אשת", "אביו", "עונש", "מניין"]
def paragraph8 : List String := ["נאמר", "כאן", "ערות", "אביך", "לא", "תגלה", "ונאמר", "להלן", "ערות", "אביו", "גלה", "מה", "באזהרה", "עשה", "הכתוב", "אמו", "שאינה", "אשת", "אביו", "כאמו", "שהיא", "אשת", "אביו", "אף", "בעונש", "עשה", "הכתוב", "אמו", "שאינה", "אשת", "אביו", "כאמו", "שהיא", "אשת", "אביו"]
def paragraph9 : List String := ["(ויקרא", "יח,", "ז)", "אמך", "היא", "משום", "אמו", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "אשת", "אב"]
def paragraph10 : List String := ["ורבנן", "ערות", "אביך", "ממש"]
def paragraph11 : List String := ["האי", "(ויקרא", "יח,", "כב)", "מואת", "זכר", "נפקא", "לחייב", "עליו", "שתים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context54ap1 : List String := ["תניא", "כוותיה", "דרבא", "(ויקרא", "כ,", "יא)", "איש", "פרט", "לקטן"]
def context54ap15 : List String := ["איכא", "דאמרי", "דלא", "כרבי", "יהודה"]
def context54ap12 : List String := ["וכדרב", "יהודה", "דאמר", "רב", "יהודה", "נכרי", "הבא", "על", "אביו", "חייב", "שתים", "הבא", "על", "אחי", "אביו", "חייב", "שתים"]
def grounds (mother wife : Bool) := (mother, wife && !mother)
def literal (general relative : Bool) := general.toNat + relative.toNat
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context54ap1.drop 0).take 3 = ["תניא", "כוותיה", "דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context54ap15.drop 3).take 2 = ["כרבי", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context54ap12.drop 2).take 3 = ["דאמר", "רב", "יהודה"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 2 = ["אזהרה", "מניין"] ∧
     (words.drop 41).take 5 = ["מה", "להלן", "באישות", "הכתוב", "מדבר"] ∧
     (words.drop 72).take 4 = ["ערות", "אמך", "לא", "תגלה"] ∧
     (words.drop 90).take 2 = ["עונש", "מניין"] ∧
     (words.drop 115).take 4 = ["אף", "בעונש", "עשה", "הכתוב"]) ∧
    (((grounds m w).1 || (grounds m w).2) = (m || w)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 132).take 4 = ["משום", "אמו", "אתה", "מחייבו"] ∧
     (words.drop 142).take 4 = ["ורבנן", "ערות", "אביך", "ממש"] ∧
     (words.drop 153).take 3 = ["לחייב", "עליו", "שתים"]) ∧
    (grounds true true = (true, false) ∧ literal true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheFathersClause
