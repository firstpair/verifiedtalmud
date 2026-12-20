import VerifiedTalmud.Catalog
/-! 95b:9, 95b:12–13, 95b:15, 95b:16–17. Distinguish loss to the purchaser alone from loss to all. In this explanation, even with purchaser loss fixed, the common-loss rationale for compromise needs both other participants to face loss too. Label the two buyers by their order in a recovery cycle. For either a debt or the marriage-contract claim, the same abstract cycle returns after three recoveries and has no fixed point. Individual priorities are assumed here. Consider the orphans who maintain the widow. They receive earnings, while the burial obligation in the statement follows inheritance of her marriage contract. The two assignments can therefore diverge. The first reading makes support obligatory as in Galilee. The second describes a widow receiving it under the Judean arrangement. The alternatives diverge if the orphans elect settlement of the contract in place of further maintenance. -/
namespace Talmud.CirclingClaimsAndTheSustainedWidow
open Catalog

def paragraph9 : List String := ["מאי", "שנא", "מהא", "דתנן", "וחוזרות", "חלילה", "עד", "שיעשו", "פשרה", "ביניהן", "התם", "אית", "להו", "פסידא", "לכולהו", "הכא", "לוקח", "הוא", "דאית", "ליה", "פסידא"]
def paragraph12 : List String := ["וכן", "בעל", "חוב:", "תנא", "וכן", "בעל", "חוב", "ושני", "לקוחות"]
def paragraph13 : List String := ["וכן", "אשה", "בעלת", "חוב", "ושני", "לקוחות:"]
def paragraph15 : List String := ["מתני׳", "אלמנה", "ניזונת", "מנכסי", "יתומים", "מעשה", "ידיה", "שלהן", "ואין", "חייבין", "בקבורתה", "יורשיה", "יורשי", "כתובתה", "חייבין", "בקבורתה:"]
def paragraph16 : List String := ["גמ׳", "איבעיא", "להו", "ניזונת", "תנן", "או", "הניזונת", "תנן", "ניזונת", "תנן", "וכאנשי", "גליל", "ולא", "סגי", "דלא", "יהבי", "לה"]
def paragraph17 : List String := ["או", "דלמא", "הניזונת", "תנן", "וכאנשי", "יהודה", "ואי", "בעו", "לא", "יהבי", "לה"]
def context95bp8 : List String := ["ואמר", "אביי", "נכסי", "ליך", "ואחריך", "לפלוני", "ומכרה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות", "ואחריך", "מיד", "בעל", "ולוקח", "מיד", "אחריך", "ומוקמינן", "לכולהו", "בידא", "דלוקח"]
def words : List String := paragraph9 ++ paragraph12 ++ paragraph13 ++ paragraph15 ++ paragraph16 ++ paragraph17

inductive Holder where
  | creditor | earlier | later
  deriving DecidableEq
open Holder
def recover : Holder → Holder
  | creditor => earlier
  | earlier => later
  | later => creditor
def earningsToOrphans (sustained : Bool) := sustained
def bury (inheritsContract : Bool) := inheritsContract
def mayStop (optionalReading electPayment : Bool) := optionalReading && electPayment

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context95bp8.drop 0).take 2 = ["ואמר", "אביי"]) else
  false

theorem loss (a b : Bool) :
    (inPassage «abaye» = true ∧
     (context95bp8.drop 18).take 4 = ["ומוקמינן", "לכולהו", "בידא", "דלוקח"] ∧
     (words.drop 4).take 6 = ["וחוזרות", "חלילה", "עד", "שיעשו", "פשרה", "ביניהן"] ∧
     (words.drop 15).take 6 = ["הכא", "לוקח", "הוא", "דאית", "ליה", "פסידא"]) ∧
    ((true && a && b) = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem cycle (h : Holder) :
    ((words.drop 25).take 5 = ["וכן", "בעל", "חוב", "ושני", "לקוחות"] ∧
     (words.drop 30).take 6 = ["וכן", "אשה", "בעלת", "חוב", "ושני", "לקוחות:"]) ∧
    (recover (recover (recover h)) = h ∧ recover h ≠ h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem differentHeirs (i : Bool) :
    ((words.drop 37).take 7 = ["אלמנה", "ניזונת", "מנכסי", "יתומים", "מעשה", "ידיה", "שלהן"] ∧
     (words.drop 47).take 5 = ["יורשיה", "יורשי", "כתובתה", "חייבין", "בקבורתה:"]) ∧
    ((earningsToOrphans true = true ∧ bury i = false) ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem wording (e : Bool) :
    ((words.drop 60).take 4 = ["ניזונת", "תנן", "וכאנשי", "גליל"] ∧
     (words.drop 71).take 9 = ["הניזונת", "תנן", "וכאנשי", "יהודה", "ואי", "בעו", "לא", "יהבי", "לה"]) ∧
    (mayStop true e ≠ mayStop false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CirclingClaimsAndTheSustainedWidow
