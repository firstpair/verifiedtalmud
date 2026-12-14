import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17a:7–8. The flags mark a denial of the loan, witnesses who prove it, and a later claim of repayment. All three make him a presumed liar for that sum. The first flag marks one presumed a liar about the cloak, the second proof that it was given. Without proof he must still give it. -/
namespace Talmud.ClaimedPaymentAfterDenial
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מנה", "לי", "בידך", "והלה", "אומר", "אין", "לך", "בידי", "כלום", "והעדים", "מעידים", "אותו", "שיש", "לו", "וחזר", "ואמר", "פרעתי", "הוחזק", "כפרן", "לאותו", "ממון"]
def paragraph8 : List String := ["כי", "הא", "דשבתאי", "בריה", "דרבי", "מרינוס", "כתב", "לה", "לכלתיה", "איצטלא", "דמילתא", "בכתובתה", "וקבלה", "עליה", "אירכס", "כתובתה", "אמר", "(להו)", "לא", "היו", "דברים", "מעולם", "אתו", "סהדי", "ואמרי", "אין", "כתב", "לה", "לסוף", "אמר", "להו", "פרעתיה", "אתא", "לקמיה", "דרבי", "חייא", "א\"ל", "הוחזקת", "כפרן", "לאותה", "איצטלא:"]

def words : List String := paragraph7 ++ paragraph8
abbrev liar (denied witnessesProve claimsPaid : Bool) := denied && witnessesProve && claimsPaid
abbrev mustPay (establishedLiar proofOfPayment : Bool) := establishedLiar && !proofOfPayment

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["יוחנן", "מנה", "לי", "בידך"]) else
  if p = «shabbetai-b-marinus» then decide ((words.drop 30).take 4 = ["דשבתאי", "בריה", "דרבי", "מרינוס"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 61).take 3 = ["לקמיה", "דרבי", "חייא"]) else
  false

theorem textualCase (w c : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shabbetai-b-marinus» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 24).take 4 = ["הוחזק", "כפרן", "לאותו", "ממון"]) ∧
    (liar true true true = true ∧ liar false w c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shabbetai-b-marinus» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 65).take 3 = ["הוחזקת", "כפרן", "לאותה"]) ∧
    (mustPay true false = true ∧ mustPay false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ClaimedPaymentAfterDenial
