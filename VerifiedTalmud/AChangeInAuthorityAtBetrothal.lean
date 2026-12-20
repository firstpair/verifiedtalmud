import VerifiedTalmud.Catalog
/-! 46b:10–11, 46b:12, 46b:13, 46b:14. The objection to Rav Yehuda’s analogy contrasts complete release from a master with a betrothal before marriage. Loss of exclusivity alone is compatible with retained authority if it becomes shared. Represent joint annulment by requiring both participants. It differs from a unilateral decision by the father when he acts and the other does not. Begin with the money case established earlier. Comparing the modes extends the father’s role to the document and intercourse cases under the stated framework. The continuation gives avoidance of enmity as a separate reason. Model two possible routes. This reason makes a difference even in the absence of a general transfer rule. -/
namespace Talmud.AChangeInAuthorityAtBetrothal
open Catalog

def paragraph10 : List String := ["אלא", "מסתברא", "דכי", "ממעט", "רחמנא", "יציאה", "דכוותה", "קא", "ממעט"]
def paragraph11 : List String := ["והא", "לא", "דמיא", "הא", "יציאה", "להא", "יציאה", "התם", "גבי", "אדון", "נפקא", "לה", "מרשותיה", "לגמרי", "יציאה", "דאב", "אכתי", "מחסרא", "מסירה", "לחופה"]
def paragraph12 : List String := ["מהפרת", "נדרים", "מיהא", "נפקא", "לה", "מרשותיה", "דתנן", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "לה", "נדריה:"]
def paragraph13 : List String := ["שטר", "וביאה:", "מנא", "לן", "אמר", "קרא", "(דברים", "כד,", "ב)", "והיתה", "לאיש", "אחר", "איתקוש", "הוויות", "להדדי:"]
def paragraph14 : List String := ["זכאי", "במציאתה:"]
def context46bp4 : List String := ["גמ׳", "בכסף", "מנלן", "אמר", "רב", "יהודה", "אמר", "קרא", "(שמות", "כא,", "יא)", "ויצאה", "חנם", "אין", "כסף", "אין", "כסף", "לאדון", "זה", "ויש", "כסף", "לאדון", "אחר", "ומנו", "אביה"]
def context47ap1 : List String := ["משום", "איבה:"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

inductive Mode where
  | money | deed | union
  deriving DecidableEq
open Mode
def exclusiveAuthority (retained shared : Bool) := retained && !shared
def transferred (analogy : Bool) (mode : Mode) := mode == money || analogy
def finds (ruleFromStrife generalTransfer : Bool) := ruleFromStrife || generalTransfer

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context46bp4.drop 3).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem objection (r s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context46bp4.drop 15).take 10 = ["אין", "כסף", "לאדון", "זה", "ויש", "כסף", "לאדון", "אחר", "ומנו", "אביה"] ∧
     (words.drop 5).take 4 = ["יציאה", "דכוותה", "קא", "ממעט"] ∧
     (words.drop 16).take 7 = ["התם", "גבי", "אדון", "נפקא", "לה", "מרשותיה", "לגמרי"] ∧
     (words.drop 25).take 4 = ["אכתי", "מחסרא", "מסירה", "לחופה"]) ∧
    ((r = true ∧ exclusiveAuthority r s = false) ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem joint (f h : Bool) :
    ((words.drop 29).take 6 = ["מהפרת", "נדרים", "מיהא", "נפקא", "לה", "מרשותיה"] ∧
     (words.drop 38).take 5 = ["אביה", "ובעלה", "מפירין", "לה", "נדריה:"]) ∧
    ((f && h) ≠ f ↔ f = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem modes (m : Mode) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 43).take 4 = ["שטר", "וביאה:", "מנא", "לן"] ∧
     (words.drop 55).take 3 = ["איתקוש", "הוויות", "להדדי:"]) ∧
    (transferred true m ≠ transferred false m ↔ m ≠ money) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem foundObject (g : Bool) :
    ((context47ap1.drop 0).take 2 = ["משום", "איבה:"] ∧
     (words.drop 58).take 2 = ["זכאי", "במציאתה:"]) ∧
    (finds true g ≠ finds false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AChangeInAuthorityAtBetrothal
