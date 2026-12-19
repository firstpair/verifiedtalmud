import VerifiedTalmud.Catalog
/-! 113b:1, 113b:3. Represent the reply by the combination of an interruption in daily visits and an expressed objection to the characterization. This models the point of the anecdote, without inferring a general character trait. Group wrath and misfortune together. The teaching pairs the arrival of the righteous with the departure of the wicked, and conversely for the unfavorable pair. -/
namespace Talmud.ElijahAndTheFourChanges
open Catalog

def paragraph1 : List String := ["קפדן", "הוה", "רגיל", "למיתי", "גביה", "איכסי'", "מיניה", "תלתא", "יומי", "ולא", "אתא", "כי", "אתא", "א\"ל", "אמאי", "לא", "אתא", "מר", "א\"ל", "קפדן", "קרית", "לי", "א\"ל", "הא", "דקמן", "דקא", "קפיד", "מר:"]
def paragraph3 : List String := ["ת\"ר", "רשע", "בא", "לעולם", "חרון", "בא", "לעולם", "שנא'", "(משלי", "יח,", "ג)", "בבא", "רשע", "בא", "גם", "בוז", "ועם", "קלון", "חרפה", "רשע", "אבד", "מן", "העולם", "טובה", "באה", "לעולם", "שנא'", "(משלי", "יא,", "י)", "ובאבוד", "רשעים", "רנה", "צדיק", "נפטר", "מן", "העולם", "רעה", "באה", "לעולם", "שנאמר", "(ישעיהו", "נז,", "א)", "הצדיק", "אבד", "ואין", "איש", "שם", "על", "לב", "ואנשי", "חסד", "נאספים", "באין", "מבין", "כי", "מפני", "הרעה", "נאסף", "הצדיק", "צדיק", "בא", "לעולם", "טובה", "באה", "לעולם", "שנאמר", "(בראשית", "ה,", "כט)", "זה", "ינחמנו", "ממעשינו", "ומעצבון", "ידינו:"]

def words : List String := paragraph1 ++ paragraph3
def context113ap16 : List String := ["דרש", "ר'", "יוסי", "בצפורי", "אבא", "אליהו"]
def missed (days : Nat) (objected : Bool) := decide (0 < days) && objected
def favorable (righteous arrives : Bool) := righteous == arrives
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context113ap16.drop 0).take 4 = ["דרש", "ר'", "יוסי", "בצפורי"]) else
  if p = «elijah» then decide ((context113ap16.drop 4).take 2 = ["אבא", "אליהו"]) else
  false

theorem illustration  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 5).take 6 = ["איכסי'", "מיניה", "תלתא", "יומי", "ולא", "אתא"] ∧
     (words.drop 23).take 5 = ["הא", "דקמן", "דקא", "קפיד", "מר:"]) ∧
    (missed 3 true = true ∧ missed 0 true = false ∧ missed 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem fourCases (righteous enters : Bool) :
    ((words.drop 29).take 6 = ["רשע", "בא", "לעולם", "חרון", "בא", "לעולם"] ∧
     (words.drop 89).take 6 = ["צדיק", "בא", "לעולם", "טובה", "באה", "לעולם"]) ∧
    (favorable righteous enters = favorable (!righteous) (!enters) ∧ favorable righteous enters ≠ favorable righteous (!enters)) := by
  refine ⟨by decide, ?_⟩
  cases righteous <;> cases enters <;> decide

end Talmud.ElijahAndTheFourChanges
