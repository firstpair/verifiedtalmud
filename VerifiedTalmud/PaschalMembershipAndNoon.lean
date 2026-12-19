import VerifiedTalmud.Catalog
/-! 61a:5, 61a:6, 61a:7–9, 61a:10, 61a:11. Test one dimension of eligibility at a time, holding the others fixed. One qualified recipient suffices however many others are included. The two outputs record validity and a direction to keep the blood moving pending the daily offering. Assume the blood has not yet been sprinkled. For slaughter only for outsiders, the doubled command establishes a condition of validity beyond a positive instruction. Take the example as evidence for a slaughter sense of the disputed root. A mere counting use would not supply that linguistic link. For a single intended recipient with other conditions satisfied, the membership and eating requirements have interchangeable roles. -/
namespace Talmud.PaschalMembershipAndNoon
open Catalog

def paragraph5 : List String := ["מתני׳", "שחטו", "שלא", "לאוכליו", "ושלא", "למנויו", "לערלים", "ולטמאים", "פסול", "לאוכליו", "ושלא", "לאוכליו", "למנויו", "ושלא", "למנויו", "למולים", "ולערלים", "לטמאים", "ולטהורים", "כשר"]
def paragraph6 : List String := ["שחטו", "קודם", "חצות", "פסול", "משום", "שנא'", "(שמות", "יב,", "ו)", "בין", "הערבים", "שחטו", "קודם", "לתמיד", "כשר", "ובלבד", "שיהא", "אחר", "ממרס", "בדמו", "עד", "שיזרק", "התמיד", "ואם", "נזרק", "כשר:"]
def paragraph7 : List String := ["גמ׳", "ת\"ר", "כיצד", "שלא", "לאוכליו", "לשום", "חולה", "או", "לשום", "זקן", "כיצד", "שלא", "למנויו", "נמנו", "עליו", "חבורה", "זו", "ושחטו", "לשם", "חבורה", "אחרת"]
def paragraph8 : List String := ["מנהני", "מילי", "דת\"ר", "(שמות", "יב,", "ד)", "במכסת", "מלמד", "שאין", "הפסח", "נשחט", "אלא", "למנויו"]
def paragraph9 : List String := ["יכול", "שחטו", "שלא", "למנויו", "יהא", "כעובר", "על", "המצוה", "וכשר", "ת\"ל", "במכסת", "תכוסו", "הכתוב", "שנה", "עליו", "לעכב"]
def paragraph10 : List String := ["ר'", "אומר", "לשון", "סורסי", "הוא", "כאדם", "שאומר", "לחבירו", "כוס", "לי", "טלה", "זה"]
def paragraph11 : List String := ["אשכחן", "שלא", "למנויו", "שלא", "לאוכליו", "מנא", "לן", "אמר", "קרא", "(שמות", "יב,", "ד)", "איש", "לפי", "אכלו", "תכוסו", "איתקש", "אוכלין", "למנויין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def groupValid (eaters others : Nat) := decide (0 < eaters ∧ eaters ≤ eaters + others)
def rite (afterNoon dailyFirst : Bool) := (afterNoon, afterNoon && !dailyFirst)
def required (member able : Bool) := member && able
def force (command repetition : Bool) := command && repetition
def rootReading (slaughter heard : Bool) := slaughter && heard

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 96).take 4 = ["ר'", "אומר", "לשון", "סורסי"]) else
  false

theorem mixedGroup (n : Nat) :
    ((words.drop 15).take 5 = ["למולים", "ולערלים", "לטמאים", "ולטהורים", "כשר"]) ∧
    (groupValid 1 n = true ∧ groupValid 0 (n+1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [groupValid] <;> omega

theorem timeAndOrder  :
    ((words.drop 20).take 4 = ["שחטו", "קודם", "חצות", "פסול"]) ∧
    (rite false false = (false,false) ∧ rite true false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem mandatoryCount  :
    ((words.drop 64).take 3 = ["לשם", "חבורה", "אחרת"] ∧
     (words.drop 75).take 5 = ["שאין", "הפסח", "נשחט", "אלא", "למנויו"] ∧
     (words.drop 92).take 4 = ["הכתוב", "שנה", "עליו", "לעכב"]) ∧
    (force true true = true ∧ required false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem syriac  :
    (inPassage «rabi» = true ∧
     (words.drop 104).take 4 = ["כוס", "לי", "טלה", "זה"]) ∧
    (rootReading true true ≠ rootReading false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem parallelExclusions (a b : Bool) :
    ((words.drop 124).take 3 = ["איתקש", "אוכלין", "למנויין"]) ∧
    (required a b = required b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PaschalMembershipAndNoon
