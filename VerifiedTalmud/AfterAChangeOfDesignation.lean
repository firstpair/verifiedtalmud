import VerifiedTalmud.Catalog
/-! 2a:9, 2a:10. For Rava’s burnt offering distinguish loss of credit toward a vow from the duty of proper blood application. With the first deviation fixed, the second adds a fault even though credit cannot be restored. Restrict to the otherwise valid offering in this discussion. Treat the two acts as the relevant designation checks and classify a failure as a voluntary gift under the verse’s interpretation. -/
namespace Talmud.AfterAChangeOfDesignation
open Catalog

def paragraph9 : List String := ["איבעית", "אימא", "סברא", "איבעית", "אימא", "קרא", "איבעית", "אימא", "סברא", "משום", "דשני", "בה", "כל", "הני", "לישני", "בה", "וליזיל"]
def paragraph10 : List String := ["איבעית", "אימא", "קרא", "(דברים", "כג,", "כד)", "מוצא", "שפתיך", "תשמור", "ועשית", "כאשר", "נדרת", "לה'", "אלהיך", "נדבה", "וגו'", "האי", "נדבה"]
def context2ap8 : List String := ["וכדרבא", "דאמר", "רבא", "עולה", "ששחטה", "שלא", "לשמה", "אסור", "לזרוק", "דמה", "שלא", "לשמה"]
def context2bp1 : List String := ["נדר", "הוא", "אלא", "אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לא", "נדבה", "יהא"]
def words : List String := paragraph9 ++ paragraph10

def credit (first later : Bool) := first && later
def faultCount (first later : Bool) :=
  (if first then 0 else 1) + (if later then 0 else 1 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context2ap8.drop 1).take 2 = ["דאמר", "רבא"]) else
  false

theorem independentDuty (l : Bool) :
    (inPassage «rava» = true ∧
     (context2ap8.drop 7).take 5 = ["אסור", "לזרוק", "דמה", "שלא", "לשמה"] ∧
     (words.drop 9).take 8 = ["משום", "דשני", "בה", "כל", "הני", "לישני", "בה", "וליזיל"]) ∧
    (credit false l = false ∧ (faultCount false true < faultCount false l ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem giftWithoutCredit (f l : Bool) :
    (inPassage «rava» = true ∧
     (context2bp1.drop 3).take 10 = ["אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לא", "נדבה", "יהא"] ∧
     (words.drop 23).take 6 = ["מוצא", "שפתיך", "תשמור", "ועשית", "כאשר", "נדרת"] ∧
     (words.drop 31).take 1 = ["נדבה"]) ∧
    (credit f l = false ↔ 0 < faultCount f l) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.AfterAChangeOfDesignation
