import VerifiedTalmud.Catalog
/-! 74a:4–5. The tanna lists only items both counted individually and forbidden for benefit; a carcass piece or leaven alone fails one test. The statement is attributed to one of the two (“and some say”); both are named. As orla they are counted items forbidden for benefit, so they meet both tests, and the mishna should have listed them; an item that is not counted would not. -/
namespace Talmud.CountedAndForbiddenForBenefit
open Catalog

def paragraph4 : List String := ["גמ׳", "תנא", "מאי", "קחשיב", "אי", "דבר", "שבמנין", "קחשיב", "ליתני", "נמי", "חתיכות", "נבילה", "אי", "איסורי", "הנאה", "קא", "חשיב", "ליתני", "נמי", "חמץ", "בפסח", "א\"ר", "חייא", "בר", "אבא", "ואיתימא", "ר'", "יצחק", "נפחא", "האי", "תנא", "תרתי", "אית", "ליה", "דבר", "שבמנין", "ואיסורי", "הנאה"]
def paragraph5 : List String := ["וליתני", "אגוזי", "פרך", "ורימוני", "בדן", "דדבר", "שבמנין", "ואיסורי", "הנאה", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev listed (counted benefitForbidden : Bool) : Bool := counted && benefitForbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 21).take 4 = ["א\"ר", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 26).take 3 = ["ר'", "יצחק", "נפחא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 29).take 9 = ["האי", "תנא", "תרתי", "אית", "ליה", "דבר", "שבמנין", "ואיסורי", "הנאה"]) ∧
    (listed true true = true ∧ listed c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (words.drop 38).take 5 = ["וליתני", "אגוזי", "פרך", "ורימוני", "בדן"]) ∧
    (listed true true = true ∧ listed false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CountedAndForbiddenForBenefit
