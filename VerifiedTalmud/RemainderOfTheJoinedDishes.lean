import VerifiedTalmud.Catalog
/-! 15b:3–4. The flags mark that the dish was eaten or lost and that some of it is left. If it was eaten or lost with nothing left, he may not rely on it. The flags mark a Festival on Shabbat eve and the risk of forgetting Shabbat. “Remember the Shabbat day”: remember it when something comes to make you forget it. -/
namespace Talmud.RemainderOfTheJoinedDishes
open Catalog

def paragraph3 : List String := ["אכלו", "או", "שאבד", "לא", "יבשל", "עליו", "בתחלה", "ואם", "שייר", "ממנו", "כל", "שהוא", "סומך", "עליו", "לשבת:"]
def paragraph4 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "שמואל", "דאמר", "קרא", "(שמות", "כ,", "ז)", "זכור", "את", "יום", "השבת", "לקדשו", "זכרהו", "מאחר", "שבא", "להשכיחו"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayRely (ateOrLost leftover : Bool) : Bool := !ateOrLost || leftover
abbrev remember (festivalEve risksForgetting : Bool) : Bool := festivalEve && risksForgetting

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 3 = ["אמר", "שמואל", "דאמר"]) else
  false

theorem textualCase (a l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["אכלו", "או", "שאבד", "לא", "יבשל"]) ∧
    (mayRely a l = false ↔ a = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

theorem consequence (f r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 4 = ["זכרהו", "מאחר", "שבא", "להשכיחו"]) ∧
    (remember f r = true ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.RemainderOfTheJoinedDishes
