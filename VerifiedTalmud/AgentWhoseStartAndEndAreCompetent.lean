import VerifiedTalmud.Catalog
/-! 23a:14–16. The first flag says the agent was competent when he received the bill, the second that he is competent when he delivers it. A minor who grew up fails the first; one who became deaf and recovered meets both. The first flag says the agent knows from whom he takes the bill, the second that he knows to whom he gives it. A blind man knows neither, so he is unfit. -/
namespace Talmud.AgentWhoseStartAndEndAreCompetent
open Catalog

def paragraph14 : List String := ["קיבל", "הקטן", "והגדיל", "חרש", "ונתפקח", "סומא", "ונתפתח", "שוטה", "ונשתפה", "עובד", "כוכבים", "ונתגייר", "פסול"]
def paragraph15 : List String := ["אבל", "פקח", "ונתחרש", "וחזר", "ונתפקח", "פתוח", "ונסתמא", "וחזר", "ונתפתח", "שפוי", "ונשתטה", "וחזר", "ונשתפה", "כשר", "זה", "הכלל", "כל", "שתחילתו", "וסופו", "בדעת", "כשר:"]
def paragraph16 : List String := ["גמ׳", "בשלמא", "חרש", "שוטה", "וקטן", "דלאו", "בני", "דיעה", "נינהו", "עובד", "כוכבים", "נמי", "דלאו", "בר", "היתירא", "הוא", "אלא", "סומא", "אמאי", "לא", "אמר", "רב", "ששת", "לפי", "שאינו", "יודע", "ממי", "נוטלו", "ולמי", "נותנו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fitAgent (competentAtStart competentAtEnd : Bool) : Bool := competentAtStart && competentAtEnd
abbrev blindFit (knowsGiver knowsRecipient : Bool) : Bool := knowsGiver && knowsRecipient

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 55).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 7 = ["זה", "הכלל", "כל", "שתחילתו", "וסופו", "בדעת", "כשר:"]) ∧
    (fitAgent a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 57).take 7 = ["לפי", "שאינו", "יודע", "ממי", "נוטלו", "ולמי", "נותנו"]) ∧
    (blindFit false false = false ∧ blindFit true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentWhoseStartAndEndAreCompetent
