import VerifiedTalmud.Catalog
/-! 6a:5–8. The first flag marks the wording “my sin offering” and the second a person who owes one. Without “my” the words have no effect. A true flag marks a bill of divorce, where a man does not divorce another’s wife. Elsewhere Rava requires unambiguous intimations even on the Rabbis’ view. -/
namespace Talmud.MySinOffering
open Catalog

def paragraph5 : List String := ["מיתיבי", "הרי", "זו", "חטאת", "הרי", "זו", "אשם", "אע''פ", "שהוא", "חייב", "חטאת", "ואשם", "לא", "אמר", "כלום", "הרי", "זו", "חטאתי", "הרי", "זו", "אשמי", "אם", "היה", "מחויב", "דבריו", "קיימין", "תיובתא", "דאביי"]
def paragraph6 : List String := ["אמר", "לך", "אביי", "הא", "מני", "ר'", "יהודה", "היא", "והא", "אביי", "הוא", "דאמר", "אנא", "דאמרי", "אפילו", "לרבי", "יהודה", "הדר", "ביה"]
def paragraph7 : List String := ["אלא", "לימא", "רבא", "דאמר", "כרבי", "יהודה"]
def paragraph8 : List String := ["אמר", "לך", "רבא", "אנא", "דאמרי", "אפילו", "לרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "דלא", "בעינן", "ידים", "מוכיחות", "אלא", "גבי", "גט", "דאין", "אדם", "מגרש", "את", "אשת", "חבירו", "אבל", "בעלמא", "בעינן", "ידים", "מוכיחות"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev takesEffect (saysMine liable : Bool) := saysMine && liable
abbrev needsClearWording (bill : Bool) := !bill

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 30).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 49).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 43).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 11 = ["הרי", "זו", "חטאתי", "הרי", "זו", "אשמי", "אם", "היה", "מחויב", "דבריו", "קיימין"]) ∧
    (takesEffect false l = false ∧ (takesEffect true l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 78).take 5 = ["אבל", "בעלמא", "בעינן", "ידים", "מוכיחות"]) ∧
    (needsClearWording g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MySinOffering
