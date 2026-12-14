import VerifiedTalmud.Catalog
/-! 96b:1–2. The flags mark Shabbat and carrying from a private to the public domain. Moses proclaimed that no one should bring contributions out from their tents on Shabbat. Perhaps Moses spoke on a weekday, when nothing is forbidden; hence the verbal analogy from Yom Kippur. -/
namespace Talmud.ProclamationInTheCamp
open Catalog

def paragraph1 : List String := ["גמ׳", "מכדי", "זריקה", "תולדה", "דהוצאה", "היא", "הוצאה", "גופה", "היכא", "כתיבא", "א\"ר", "יוחנן", "דאמר", "קרא", "(שמות", "לו,", "ו)", "ויצו", "משה", "ויעבירו", "קול", "במחנה", "משה", "היכן", "הוה", "יתיב", "במחנה", "לויה", "ומחנה", "לויה", "רה\"ר", "הואי", "וקאמר", "להו", "לישראל", "לא", "תפיקו", "ותיתו", "מרה\"י", "דידכו", "לרה\"ר"]
def paragraph2 : List String := ["וממאי", "דבשבת", "קאי", "דילמא", "בחול", "קאי", "ומשום", "דשלימא", "לה", "מלאכה", "כדכתיב", "(שמות", "לו,", "ז)", "והמלאכה", "היתה", "דים", "וגו'", "גמר", "העברה", "העברה", "מיוה\"כ"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbiddenCarry (onShabbat privateToPublic : Bool) : Bool := onShabbat && privateToPublic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «moses» then decide ((words.drop 18).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 5 = ["ויצו", "משה", "ויעבירו", "קול", "במחנה"]) ∧
    (forbiddenCarry true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 44).take 3 = ["דילמא", "בחול", "קאי"]) ∧
    (forbiddenCarry false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProclamationInTheCamp
