import VerifiedTalmud.Catalog
/-! 17b:3, 17b:4, 17b:5. Hold fixed the status of one still owing atonement after a discharge. Both readings admit the person immersed that day for corpse impurity in the red heifer rite. Compare the two readings only on the four examples listed. Yosef the Babylonian restricts the exception and also admits the lighter cases by inference. Use the distinction in the text between the lighter examples and an impurity originating in the body. These are the outcomes for burning the red heifer. -/
namespace Talmud.WhoseImpurityIsIncluded
open Catalog

def paragraph3 : List String := ["לא", "דכולי", "עלמא", "כזב", "דמי", "והכא", "בהא", "קמיפלגי", "דכתיב", "(במדבר", "יט,", "יט)", "והזה", "הטהור", "מכלל", "שהוא", "טמא", "לימד", "על", "טבול", "יום", "שכשר", "בפרה"]
def paragraph4 : List String := ["מר", "סבר", "טומאה", "דכל", "התורה", "כולה", "ומר", "סבר", "טומאה", "דהך", "פרשה"]
def paragraph5 : List String := ["הלכך", "אונן", "וטבול", "יום", "דטמא", "שרץ", "דקילי", "אתו", "בקל", "וחומר", "מטבול", "יום", "דמת", "אבל", "מחוסר", "כפורים", "דזב", "דחמיר", "שכן", "טומאה", "יוצאה", "עליו", "מגופו", "לא:"]
def context17bp2 : List String := ["ומחוסר", "כפורים", "דזב", "כזב", "דמי", "תנאי", "היא", "דתניא", "שרפה", "אונן", "ומחוסר", "כפורים", "כשרה", "יוסף", "הבבלי", "אומר", "אונן", "כשרה", "מחוסר", "כפורים", "פסולה", "מאי", "לאו", "בהא", "קמיפלגי", "מר", "סבר", "מחוסר", "כפורים", "דזב", "כזב", "דמי", "ומר", "סבר", "לאו", "כזב", "דמי"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

inductive Condition where
  | mourner | immersedCreeping | immersedCorpse | stillOwes
  deriving DecidableEq
def allowed (broad : Bool) (c : Condition) := broad || decide (c ≠ .stillOwes)

def inPassage (p : Person) : Bool :=
  if p = «issi-b-yehudah» then decide ((context17bp2.drop 13).take 2 = ["יוסף", "הבבלי"]) else
  false

theorem commonStartingPoint (b : Bool) :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 1).take 4 = ["דכולי", "עלמא", "כזב", "דמי"] ∧
     (words.drop 17).take 6 = ["לימד", "על", "טבול", "יום", "שכשר", "בפרה"]) ∧
    (allowed b .immersedCorpse = true ∧ (allowed b .stillOwes = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem scopeOfTheSection (c : Condition) :
    (inPassage «issi-b-yehudah» = true ∧
     (context17bp2.drop 18).take 3 = ["מחוסר", "כפורים", "פסולה"] ∧
     (words.drop 25).take 4 = ["טומאה", "דכל", "התורה", "כולה"] ∧
     (words.drop 31).take 3 = ["טומאה", "דהך", "פרשה"]) ∧
    (allowed true c ≠ allowed false c ↔ c = .stillOwes) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem lighterCases :
    (inPassage «issi-b-yehudah» = true ∧
     (words.drop 35).take 5 = ["אונן", "וטבול", "יום", "דטמא", "שרץ"] ∧
     (words.drop 47).take 5 = ["אבל", "מחוסר", "כפורים", "דזב", "דחמיר"]) ∧
    (allowed false .mourner ∧ allowed false .immersedCreeping ∧ ¬allowed false .stillOwes) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseImpurityIsIncluded
