import VerifiedTalmud.Catalog
/-! 94b:12, 94b:13, 94b:14. Count the three further details cited in reply as separate candidates. Even setting one aside, selecting one for illustration can leave another unmentioned. Index the return by the number of steps outside. Impurity changes the preliminary operation while washing and breaking retain their separate destinations. Count scouring and rinsing separately. An impure object needs one additional operation, and only copper then needs four steps. -/
namespace Talmud.ReturnToASacredPlace
open Catalog

def paragraph12 : List String := ["וליטעמיך", "האיכא", "קרן", "(בדם)", "האיכא", "אצבע", "האיכא", "חודה", "אלא", "חד", "מתרי", "תלתא", "חומרי", "נקט:"]
def paragraph13 : List String := ["מתני׳", "בגד", "שיצא", "חוץ", "לקלעים", "נכנס", "ומכבסו", "במקום", "קדוש", "נטמא", "חוץ", "לקלעים", "קורעו", "נכנס", "ומכבסו", "במקום", "קדוש", "כלי", "חרס", "שיצא", "חוץ", "לקלעים", "נכנס", "ושוברו", "במקום", "קדוש", "נטמא", "חוץ", "לקלעים", "נוקבו", "ונכנס", "ושוברו", "במקום", "קדוש"]
def paragraph14 : List String := ["כלי", "נחשת", "שיצא", "חוץ", "לקלעים", "נכנס", "ומורקו", "ושוטפו", "במקום", "קדוש", "נטמא", "חוץ", "לקלעים", "פוחתו", "ונכנס", "ומורקו", "ושוטפו", "במקום", "קדוש:"]
def context94bp11 : List String := ["שכן", "טעונה", "ארבע", "מתנות", "כר'", "ישמעאל", "דאמר", "כל", "דמים", "טעונין", "ד'", "מתנות", "על", "ד'", "קרנות"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14

inductive ObjectKind where
  | cloth | clay | copper
  deriving DecidableEq
inductive Action where
  | tear | puncture | breach | enter | wash | breakPot | scour | rinse
  deriving DecidableEq
open Action
def preparatory : ObjectKind → Action
  | .cloth => tear
  | .clay => puncture
  | .copper => breach
def inside : ObjectKind → List Action
  | .cloth => [enter, wash]
  | .clay => [enter, breakPot]
  | .copper => [enter, scour, rinse]
def procedure (k : ObjectKind) (impure : Bool) :=
  if impure then preparatory k :: inside k else inside k

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context94bp11.drop 5).take 1 = ["ישמעאל"]) else
  false

theorem selection (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 10 = ["האיכא", "אצבע", "האיכא", "חודה", "אלא", "חד", "מתרי", "תלתא", "חומרי", "נקט:"]) ∧
    (3 ≤ n → 1 < n - 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem beforeReentry (p : Bool) :
    ((words.drop 26).take 5 = ["קורעו", "נכנס", "ומכבסו", "במקום", "קדוש"] ∧
     (words.drop 43).take 5 = ["נוקבו", "ונכנס", "ושוברו", "במקום", "קדוש"]) ∧
    ((procedure .cloth p).drop (if p then 1 else 0) = [enter, wash] ∧ (procedure .clay p).drop (if p then 1 else 0) = [enter, breakPot]) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem twoOperations (k : ObjectKind) :
    ((words.drop 61).take 6 = ["פוחתו", "ונכנס", "ומורקו", "ושוטפו", "במקום", "קדוש:"]) ∧
    ((procedure k true).length = (procedure k false).length + 1 ∧ ((procedure k true).length = 4 ↔ k = .copper)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ReturnToASacredPlace
