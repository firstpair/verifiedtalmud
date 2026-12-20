import VerifiedTalmud.Catalog
/-! 72a:10. Abaye supplies a contextual distinction. Compare a condition attached to a present act with a purported act deferred until after death. Once the condition is met, only the first form operates in these cases. Both formulations supply a present marker. Under either, the death condition must still be fulfilled. The ambiguous combined wording in the next clause is outside this test. -/
namespace Talmud.IfIDieAndThePresentMarker
open Catalog

def words : List String := ["גמ׳", "אלמא", "אם", "מתי", "כלאחר", "מיתה", "דמי", "והדר", "תני", "מהיום", "אם", "מתי", "מעכשיו", "אם", "מתי", "אלמא", "אם", "מתי", "לאו", "כלאחר", "מיתה", "דמי"]
def context72ap11 : List String := ["אמר", "אביי", "אם", "מתי", "שתי", "לשונות", "משמע", "משמע", "כמעכשיו", "ומשמע", "כלאחר", "מיתה"]
def context72ap7 : List String := ["מתני׳", "זה", "גיטיך", "אם", "מתי", "זה", "גיטיך", "מחולי", "זה", "זה", "גיטיך", "לאחר", "מיתה", "לא", "אמר", "כלום", "מהיום", "אם", "מתי", "מעכשיו", "אם", "מתי", "ה\"ז", "גט"]
def context72ap12 : List String := ["אמר", "לה", "מהיום", "כמאן", "דאמר", "לה", "מעכשיו", "דמי", "לא", "אמר", "לה", "מהיום", "כמאן", "דאמר", "לה", "לאחר", "מיתה", "דמי:"]


inductive Marker where
  | absent | today | now
  deriving DecidableEq
open Marker
def tookEffect (marker : Marker) (fulfilled : Bool) := marker != absent && fulfilled

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context72ap11.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem readings (m : Marker) (f : Bool) :
    (inPassage «abaye» = true ∧
     (context72ap12.drop 8).take 10 = ["לא", "אמר", "לה", "מהיום", "כמאן", "דאמר", "לה", "לאחר", "מיתה", "דמי:"] ∧
     (words.drop 1).take 6 = ["אלמא", "אם", "מתי", "כלאחר", "מיתה", "דמי"] ∧
     (words.drop 15).take 7 = ["אלמא", "אם", "מתי", "לאו", "כלאחר", "מיתה", "דמי"]) ∧
    ((tookEffect m true = true ↔ m ≠ absent) ∧ tookEffect absent f = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem equivalence (f : Bool) :
    (inPassage «abaye» = true ∧
     (context72ap7.drop 16).take 8 = ["מהיום", "אם", "מתי", "מעכשיו", "אם", "מתי", "ה\"ז", "גט"] ∧
     (words.drop 9).take 6 = ["מהיום", "אם", "מתי", "מעכשיו", "אם", "מתי"]) ∧
    (tookEffect today f = tookEffect now f ∧ (tookEffect today f ≠ tookEffect absent f ↔ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.IfIDieAndThePresentMarker
