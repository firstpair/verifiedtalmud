import VerifiedTalmud.Catalog
import VerifiedTalmud.HoldingTheCloakAndSharingTheOverlap
/-! 3a:4, 3a:15, 3a:16. In comparing Rabbi Yosei with the Rabbis, track the disputed remainder under the Rabbis’ answer. The deposit’s extra hundred belongs to only one, whereas joint ownership of the cloak is possible. Use Rabbi Ḥiyya’s proposed extension of partial admission. The established sum is paid. Exactly a positive proper part leaves a remainder subject to this oath. Treat possession as evidence of half. Reuse the equal allocation on 2a. The established part equals the disputed remainder, as in fifty proved out of a hundred. -/
namespace Talmud.TheDisputedRemainderAndHalfProof
open Catalog

def paragraph4 : List String := ["אלא", "מאי", "רבנן", "כיון", "דאמרי", "רבנן", "השאר", "יהא", "מונח", "עד", "שיבא", "אליהו", "הא", "נמי", "כשאר", "דמי", "דספיקא", "היא"]
def paragraph15 : List String := ["שלא", "תהא", "הודאת", "פיו", "גדולה", "מהעדאת", "עדים", "מק\"ו"]
def paragraph16 : List String := ["ותנא", "תונא", "שנים", "אוחזין", "בטלית", "זה", "אומר", "אני", "מצאתיה", "וכו'", "והא", "הכא", "כיון", "דתפיס", "אנן", "סהדי", "דמאי", "דתפיס", "האי", "דידיה", "הוא", "ומאי", "דתפיס", "האי", "דידיה", "הוא", "וקתני", "ישבע"]
def context3ap3 : List String := ["לימא", "מתניתין", "דלא", "כרבי", "יוסי", "דאי", "כרבי", "יוסי", "הא", "אמר", "א\"כ", "מה", "הפסיד", "רמאי", "אלא", "הכל", "יהא", "מונח", "עד", "שיבא", "אליהו"]
def context3ap14 : List String := ["תני", "רבי", "חייא", "מנה", "לי", "בידך", "והלה", "אומר", "אין", "לך", "בידי", "כלום", "והעדים", "מעידים", "אותו", "שיש", "לו", "חמשים", "זוז", "נותן", "לו", "חמשים", "זוז", "וישבע", "על", "השאר"]
def context3ap5 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "רבנן", "התם", "דודאי", "האי", "מנה", "דחד", "מינייהו", "הוא", "אמרי", "רבנן", "יהא", "מונח", "עד", "שיבא", "אליהו", "הכא", "דאיכא", "למימר", "דתרוייהו", "הוא", "אמרי", "רבנן", "פלגי", "בשבועה"]
def words : List String := paragraph4 ++ paragraph15 ++ paragraph16

def withhold (uncertain possibleJoint : Bool) := uncertain && !possibleJoint
def remainder (amount proved : Nat) := amount - proved
def partialOath (amount proved : Nat) := 0 < proved ∧ 0 < remainder amount proved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context3ap3.drop 3).take 2 = ["כרבי", "יוסי"]) else
  if p = «elijah» then decide ((words.drop 9).take 3 = ["עד", "שיבא", "אליהו"]) else
  if p = «rabbi-chiyya» then decide ((context3ap14.drop 0).take 3 = ["תני", "רבי", "חייא"]) else
  false

theorem pending (possible : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (context3ap5.drop 20).take 5 = ["הכא", "דאיכא", "למימר", "דתרוייהו", "הוא"] ∧
     (words.drop 6).take 12 = ["השאר", "יהא", "מונח", "עד", "שיבא", "אליהו", "הא", "נמי", "כשאר", "דמי", "דספיקא", "היא"]) ∧
    (withhold true possible = true ↔ possible = false) := by
  refine ⟨by decide, ?_⟩
  cases possible <;> decide

theorem provedDebt (total paid : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (context3ap14.drop 19).take 7 = ["נותן", "לו", "חמשים", "זוז", "וישבע", "על", "השאר"] ∧
     (words.drop 18).take 8 = ["שלא", "תהא", "הודאת", "פיו", "גדולה", "מהעדאת", "עדים", "מק\"ו"]) ∧
    ((partialOath total paid ↔ 0 < paid ∧ paid < total) ∧ (paid ≤ total → paid + remainder total paid = total)) := by
  refine ⟨by decide, ?_⟩
  unfold partialOath remainder
  omega

theorem parallel (half : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (context3ap14.drop 19).take 7 = ["נותן", "לו", "חמשים", "זוז", "וישבע", "על", "השאר"] ∧
     (words.drop 28).take 3 = ["שנים", "אוחזין", "בטלית"] ∧
     (words.drop 40).take 7 = ["אנן", "סהדי", "דמאי", "דתפיס", "האי", "דידיה", "הוא"] ∧
     (words.drop 52).take 2 = ["וקתני", "ישבע"]) ∧
    (0 < half → HoldingTheCloakAndSharingTheOverlap.twiceShare (2*half) (2*half) (2*half) = 2*half ∧ remainder (2*half) half = half ∧ partialOath (2*half) half ∧ remainder 100 50 = 50) := by
  refine ⟨by decide, ?_⟩
  unfold partialOath remainder HoldingTheCloakAndSharingTheOverlap.twiceShare HoldingTheCloakAndSharingTheOverlap.overlap
  omega

end Talmud.TheDisputedRemainderAndHalfProof
