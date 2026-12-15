import VerifiedTalmud.Catalog
/-! 67a:4–5. If he incited two men, they are his witnesses and he is stoned on their testimony; any number of listeners from two up suffices, while one alone does not. The first flag marks a cunning inciter who will not speak before two, the second that he spoke to one man alone; then witnesses are hidden behind the fence while that man asks him to repeat his words. -/
namespace Talmud.HidingWitnessesForTheInciter
open Catalog

def paragraph4 : List String := ["אמר", "לשנים", "הן", "עדיו", "ומביאין", "אותו", "לב\"ד", "וסוקלין", "אותו", "אמר", "לאחד", "הוא", "אומר", "יש", "לי", "חבירים", "רוצים", "בכך"]
def paragraph5 : List String := ["אם", "היה", "ערום", "ואינו", "יכול", "לדבר", "בפניהם", "מכמינין", "לו", "עדים", "אחורי", "הגדר", "והוא", "אומר", "לו", "אמור", "מה", "שאמרת", "ביחוד", "והלה", "אומר", "לו", "והוא", "אומר", "לו", "היאך", "נניח", "את", "אלהינו", "שבשמים", "ונלך", "ונעבוד", "עצים", "ואבנים", "אם", "חוזר", "בו", "הרי", "זה", "מוטב", "ואם", "אמר", "כך", "היא", "חובתנו", "כך", "יפה", "לנו", "העומדין", "מאחורי", "הגדר", "מביאין", "אותו", "לבית", "דין", "וסוקלין", "אותו"]

def words : List String := paragraph4 ++ paragraph5
abbrev witnessesHeard (listeners : Nat) := decide (2 ≤ listeners)
abbrev hideWitnesses (cunning heardAlone : Bool) := cunning && heardAlone

theorem textualCase (n : Nat) :
    ((words.drop 0).take 4 = ["אמר", "לשנים", "הן", "עדיו"]) ∧
    (2 ≤ n → witnessesHeard n = true) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold witnessesHeard; exact decide_eq_true h

theorem consequence (c : Bool) :
    ((words.drop 25).take 5 = ["מכמינין", "לו", "עדים", "אחורי", "הגדר"]) ∧
    (hideWitnesses c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HidingWitnessesForTheInciter
