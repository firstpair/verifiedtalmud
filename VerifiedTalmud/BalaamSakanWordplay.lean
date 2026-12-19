import VerifiedTalmud.Catalog
/-! 105b:4. In the Balaam discussion the final nun and the medial nun are treated as variants. Select only samekh, kaf and nun to test the proposed wordplay. The word for companion has the same selected sequence. This verifies the textual comparison alone. -/
namespace Talmud.BalaamSakanWordplay
open Catalog

def words : List String := ["ולא", "עוד", "אלא", "שאני", "עושה", "[לך]", "מעשה", "אישות", "בלילה", "כתיב", "הכא", "(במדבר", "כב,", "ל)", "ההסכן", "הסכנתי", "וכתיב", "התם", "(מלכים", "א", "א,", "ב)", "ותהי", "לו", "סוכנת"]

def context105bp6 : List String := ["והיינו", "דקאמר", "להו", "נביא", "לישראל", "(מיכה", "ו,", "ה)", "עמי", "זכר", "נא", "מה", "יעץ", "בלק", "מלך", "מואב", "ומה", "ענה", "אותו", "בלעם", "בן", "בעור", "מן", "השטים", "ועד", "הגלגל", "למען", "דעת", "צדקות", "ה'", "מאי", "למען", "דעת", "צדקות", "ה'", "אמר", "להן", "הקב\"ה", "לישראל", "דעו", "נא", "כמה", "צדקות", "עשיתי", "עמכם", "שלא", "כעסתי", "כל", "אותן", "הימים", "בימי", "בלעם", "הרשע", "שאילמלא", "כעסתי", "כל", "אותן", "הימים", "לא", "נשתייר", "משונאיהן", "של", "ישראל", "שריד", "ופליט"]
def stemLetters (s : String) : List Char :=
  (s.toList.filter fun c => ['ס','כ','נ','ן'].contains c).map (fun c => if c = 'ן' then 'נ' else c)
def inPassage (p : Person) : Bool :=
  if p = «balaam» then decide ((context105bp6.drop 19).take 3 = ["בלעם", "בן", "בעור"]) else
  false

theorem textualCase  :
    (inPassage «balaam» = true ∧
     (words.drop 14).take 2 = ["ההסכן", "הסכנתי"]) ∧
    (stemLetters "ההסכן" = stemLetters "הסכנתי" ∧ stemLetters "הסכנתי" = "סכנ".toList) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «balaam» = true ∧
     (words.drop 22).take 3 = ["ותהי", "לו", "סוכנת"]) ∧
    (stemLetters "סוכנת" = stemLetters "ההסכן" ∧ "סוכנת" ≠ "ההסכן") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BalaamSakanWordplay
