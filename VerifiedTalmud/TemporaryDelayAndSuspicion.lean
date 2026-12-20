import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:11. On Rabba’s explanation even a debtor who temporarily denies the balance may intend repayment. In this countermodel no suspicion of permanent appropriation follows in that case. Rav Idi bar Avin reports Rav Ḥisda’s distinction about testimonial eligibility. Where delay explains the loan denial alone, identical denials can receive opposite assessments. -/
namespace Talmud.TemporaryDelayAndSuspicion
open Catalog

def words : List String := ["התם", "אשתמוטי", "קא", "משתמיט", "ליה", "כדרבה"]
def context5bp12 : List String := ["תדע", "דאמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא", "הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]
def context5bp10 : List String := ["לא", "אמרינן", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא", "דאי", "לא", "תימא", "הכי", "האי", "דאמר", "רחמנא", "מודה", "מקצת", "הטענה", "ישבע", "נימא", "מיגו", "דחשיד", "אממונא", "חשיד", "אשבועתא"]


def suspicion (denial temporary : Bool) := denial && !temporary

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 1 = ["כדרבה"]) else
  if p = «rav-idi-bar-avin-unspecified» then decide ((context5bp12.drop 1).take 5 = ["דאמר", "רב", "אידי", "בר", "אבין"]) else
  if p = «rav-chisda» then decide ((context5bp12.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem proofFails (denied : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (context5bp10.drop 14).take 4 = ["מודה", "מקצת", "הטענה", "ישבע"] ∧
     (words.drop 0).take 6 = ["התם", "אשתמוטי", "קא", "משתמיט", "ליה", "כדרבה"]) ∧
    (suspicion denied true = false ∧ (suspicion denied false ≠ suspicion denied true ↔ denied = true)) := by
  refine ⟨by decide, ?_⟩
  cases denied <;> decide

theorem contrast :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-idi-bar-avin-unspecified» = true ∧
     inPassage «rav-chisda» = true ∧
     (context5bp12.drop 9).take 7 = ["הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"] ∧
     (words.drop 1).take 4 = ["אשתמוטי", "קא", "משתמיט", "ליה"]) ∧
    (suspicion true true = false ∧ suspicion true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TemporaryDelayAndSuspicion
