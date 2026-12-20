import VerifiedTalmud.Catalog
/-! 108a:1, 108a:2, 108a:3. Track only the personal fee from the return of lost property. Directing the entire amount to the sanctuary leaves no personal payment, even where a fee is customary. Represent lost, collected and expected payments as included in the appropriation. For someone already represented, changing the payment status adds no new participation. Model the replies separately. Rav Oshaya invokes Ḥanan’s treatment of a volunteer’s expenditure. Rava considers a debt whose repayment is at the borrower’s discretion. Either removes one premise for the disputed benefit. -/
namespace Talmud.WhenRepaymentCountsAsBenefit
open Catalog

def paragraph1 : List String := ["שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "אבידתו", "ובמקום", "שנוטלין", "שכר", "תפול", "הנאה", "להקדש"]
def paragraph2 : List String := ["בשלמא", "שוקל", "לו", "את", "שקלו", "מצוה", "קעביד", "דתנן", "תורמין", "על", "האבוד", "ועל", "הגבוי", "ועל", "העתיד", "לגבות"]
def paragraph3 : List String := ["ומחזיר", "לו", "אבידתו", "נמי", "מצוה", "קעביד", "אלא", "פורע", "לו", "את", "חובו", "הא", "קמשתרשי", "ליה"]
def context107bp17 : List String := ["גמ׳", "תנן", "התם", "המודר", "הנאה", "מחבירו"]
def context108ap4 : List String := ["אמר", "רב", "אושעיא", "הא", "מני", "חנן", "היא", "דאמר", "איבד", "את", "מעותיו"]
def context108ap5 : List String := ["ורבא", "אמר", "אפי'", "תימא", "רבנן", "הכא", "במאי", "עסקינן", "שלוה", "על", "מנת", "שלא", "לפרוע"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def personalFee (fee diverted : Nat) := fee - diverted
def newlyIncluded (alreadyPaid represented : Bool) := !alreadyPaid && !represented
def debtBenefit (recognized presentlyDue : Bool) := recognized && presentlyDue

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((context108ap4.drop 0).take 3 = ["אמר", "רב", "אושעיא"]) else
  if p = «chanan-ben-avshalom» then decide ((context108ap4.drop 5).take 6 = ["חנן", "היא", "דאמר", "איבד", "את", "מעותיו"]) else
  if p = «rava» then decide ((context108ap5.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem lostItem (d f : Nat) :
    ((context107bp17.drop 3).take 3 = ["המודר", "הנאה", "מחבירו"] ∧
     (words.drop 0).take 10 = ["שוקל", "לו", "את", "שקלו", "ופורע", "את", "חובו", "ומחזיר", "לו", "אבידתו"] ∧
     (words.drop 13).take 3 = ["תפול", "הנאה", "להקדש"]) ∧
    (d ≤ f → (personalFee f d = 0 ↔ d = f)) := by
  refine ⟨by decide, ?_⟩
  unfold personalFee
  omega

theorem shekel (r : Bool) :
    ((words.drop 21).take 2 = ["מצוה", "קעביד"] ∧
     (words.drop 24).take 8 = ["תורמין", "על", "האבוד", "ועל", "הגבוי", "ועל", "העתיד", "לגבות"]) ∧
    (newlyIncluded false r = newlyIncluded true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem loan (d : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «chanan-ben-avshalom» = true ∧
     inPassage «rava» = true ∧
     (context108ap5.drop 8).take 5 = ["שלוה", "על", "מנת", "שלא", "לפרוע"] ∧
     (words.drop 32).take 14 = ["ומחזיר", "לו", "אבידתו", "נמי", "מצוה", "קעביד", "אלא", "פורע", "לו", "את", "חובו", "הא", "קמשתרשי", "ליה"]) ∧
    (debtBenefit false d = debtBenefit d false ∧ debtBenefit false d ≠ debtBenefit true true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhenRepaymentCountsAsBenefit
