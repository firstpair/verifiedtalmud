import VerifiedTalmud.Catalog
/-! 25a:3–7. Wood and stones are tangible nonfood. Sleep is intangible. Both restrictions can reach outside food, while only the oath example goes beyond tangibles. Test the proposed filters on the scope of each rule. Index giving, sleeping and throwing a pebble by zero through two. Cross past and future with affirmation and denial. A unique numbered position recovers all three coordinates regardless of whose affairs are involved. -/
namespace Talmud.TangibleSubjectsAndTwelveOaths
open Catalog

def paragraph3 : List String := ["והרי", "הקדש", "דחייל", "נמי", "אעצים", "ואבנים"]
def paragraph4 : List String := ["אלא", "כי", "קתני", "(מידי)", "דחייל", "אמידי", "דאית", "בה", "מששא", "שבועה", "דחיילא", "אמידי", "דלית", "ביה", "מששא", "כגון", "שאישן", "ושלא", "אישן", "לא", "קתני:"]
def paragraph5 : List String := ["מתני׳", "אחד", "דברים", "של", "עצמו", "ואחד", "דברים", "של", "אחרים", "ואחד", "דברים", "שיש", "בהן", "ממש", "ואחד", "דברים", "שאין", "בהן", "ממש"]
def paragraph6 : List String := ["כיצד", "אמר", "שבועה", "שאתן", "לאיש", "פלוני", "ושלא", "אתן", "שנתתי", "ושלא", "נתתי"]
def paragraph7 : List String := ["שאישן", "ושלא", "אישן", "שישנתי", "ושלא", "ישנתי", "שאזרוק", "צרור", "לים", "ושלא", "אזרוק", "שזרקתי", "ושלא", "זרקתי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def selected (reachesNonfood reachesIntangible useFood : Bool) :=
  if useFood then !reachesNonfood else !reachesIntangible
def slot (topic time polarity : Nat) := 4 * topic + 2 * time + polarity

theorem textualCase (food : Bool) :
    ((words.drop 0).take 6 = ["והרי", "הקדש", "דחייל", "נמי", "אעצים", "ואבנים"] ∧
     (words.drop 10).take 5 = ["דחייל", "אמידי", "דאית", "בה", "מששא"] ∧
     (words.drop 15).take 12 = ["שבועה", "דחיילא", "אמידי", "דלית", "ביה", "מששא", "כגון", "שאישן", "ושלא", "אישן", "לא", "קתני:"]) ∧
    (selected true false food ≠ selected true true food ↔ food = false) := by
  refine ⟨by decide, ?_⟩
  cases food <;> decide

theorem consequence (t u p : Nat) :
    ((words.drop 28).take 8 = ["אחד", "דברים", "של", "עצמו", "ואחד", "דברים", "של", "אחרים"] ∧
     (words.drop 36).take 10 = ["ואחד", "דברים", "שיש", "בהן", "ממש", "ואחד", "דברים", "שאין", "בהן", "ממש"] ∧
     (words.drop 49).take 8 = ["שאתן", "לאיש", "פלוני", "ושלא", "אתן", "שנתתי", "ושלא", "נתתי"] ∧
     (words.drop 57).take 6 = ["שאישן", "ושלא", "אישן", "שישנתי", "ושלא", "ישנתי"] ∧
     (words.drop 63).take 8 = ["שאזרוק", "צרור", "לים", "ושלא", "אזרוק", "שזרקתי", "ושלא", "זרקתי"]) ∧
    (t < 3 → u < 2 → p < 2 → slot t u p < 12 ∧ slot t u p / 4 = t ∧ (slot t u p / 2) % 2 = u ∧ slot t u p % 2 = p) := by
  refine ⟨by decide, ?_⟩
  unfold slot
  omega

end Talmud.TangibleSubjectsAndTwelveOaths
