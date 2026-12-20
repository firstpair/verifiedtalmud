import VerifiedTalmud.Catalog
import VerifiedTalmud.FullAdjustmentOfExcessLand
/-! 104a:1–2, 104a:3. Use sixteenths of a kav per sea and compare amounts to be settled, without choosing money or land. Reading either explicit clause as exceptional gives the opposite default. Rav Ashi uses the repeated offer to favor three separate cases. Applying the tolerance to a bare beit kor then excuses a full quarter-kav, while precise measurement would require settlement. -/
namespace Talmud.UnqualifiedBeitKor
open Catalog

def paragraph1 : List String := ["פחות", "כל", "שהוא", "ינכה", "יתר", "כל", "שהוא", "יחזיר", "הא", "סתמא", "כהן", "חסר", "הן", "יתר", "דמי"]
def paragraph2 : List String := ["אימא", "סיפא", "ואם", "אמר", "לו", "הן", "חסר", "הן", "יתר", "אפילו", "פיחת", "רובע", "לסאה", "או", "הותיר", "רובע", "לסאה", "הגיעו", "הא", "סתמא", "כמדה", "בחבל", "דמי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]
def paragraph3 : List String := ["ת\"ש", "בית", "כור", "עפר", "אני", "מוכר", "לך", "כבית", "כור", "עפר", "אני", "מוכר", "לך", "הן", "חסר", "הן", "יתר", "אני", "מוכר", "לך", "אפילו", "פיחת", "רובע", "לסאה", "או", "הותיר", "רובע", "לסאה", "הגיעו", "אלמא", "סתמא", "נמי", "כהן", "חסר", "הן", "יתר", "דמי", "התם", "פרושי", "קא", "מפרש", "איזהו", "בית", "כור", "שהיא", "כבית", "כור", "כגון", "דא\"ל", "הן", "חסר", "הן", "יתר"]
def context103bp6 : List String := ["גמ׳", "איבעיא", "להו", "בית", "כור", "סתמא", "מאי", "תא", "שמע", "בית", "כור", "עפר", "אני", "מוכר", "לך", "מדה", "בחבל"]
def context104ap4 : List String := ["מתקיף", "לה", "רב", "אשי", "א\"כ", "אני", "מוכר", "לך", "אני", "מוכר", "לך", "למה", "לי", "אלא", "לאו", "שמע", "מינה", "סתמא", "נמי", "כהן", "חסר", "הן", "יתר", "דמי", "שמע", "מינה:"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def demand (exactMeasure : Bool) (units : Nat) :=
  if exactMeasure then units else FullAdjustmentOfExcessLand.restore units

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context104ap4.drop 0).take 4 = ["מתקיף", "לה", "רב", "אשי"]) else
  false

theorem opposedDefaults (k : Nat) :
    ((context103bp6.drop 1).take 6 = ["איבעיא", "להו", "בית", "כור", "סתמא", "מאי"] ∧
     (words.drop 8).take 7 = ["הא", "סתמא", "כהן", "חסר", "הן", "יתר", "דמי"] ∧
     (words.drop 33).take 10 = ["הא", "סתמא", "כמדה", "בחבל", "דמי", "אלא", "מהא", "ליכא", "למשמע", "מינה"]) ∧
    ((demand true k ≠ demand false k ↔ 1 ≤ k ∧ k ≤ 4)) := by
  refine ⟨by decide, ?_⟩
  simp [demand, FullAdjustmentOfExcessLand.restore] <;> omega

theorem threeOffers :
    (inPassage «rav-ashi» = true ∧
     (words.drop 44).take 19 = ["בית", "כור", "עפר", "אני", "מוכר", "לך", "כבית", "כור", "עפר", "אני", "מוכר", "לך", "הן", "חסר", "הן", "יתר", "אני", "מוכר", "לך"] ∧
     (words.drop 80).take 4 = ["התם", "פרושי", "קא", "מפרש"]) ∧
    (demand false 4 = 0 ∧ demand true 4 = 4 ∧ demand false 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnqualifiedBeitKor
