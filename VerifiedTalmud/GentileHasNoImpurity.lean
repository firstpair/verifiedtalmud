import VerifiedTalmud.Catalog
/-! 61b:1–2. Excluded. The flag says whether purifiable. -/
namespace Talmud.GentileHasNoImpurity
open Catalog

def paragraph1 : List String := ["יצא", "עובד", "כוכבים", "שאין", "לו", "טומאה", "מנלן", "דלית", "להו", "טומאה", "דאמר", "קרא", "(במדבר", "יט,", "כ)", "ואיש", "אשר", "יטמא", "ולא", "יתחטא", "ונכרתה", "הנפש", "ההיא", "מתוך", "הקהל", "במי", "שיש", "לו", "קהל", "יצא", "זה", "שאין", "לו", "קהל"]
def paragraph2 : List String := ["ממאי", "דלמא", "כרת", "הוא", "דלא", "מיחייב", "אבל", "איטמויי", "מיטמו", "אמר", "קרא", "(במדבר", "יט,", "יט)", "והזה", "הטהור", "על", "הטמא", "כל", "שיש", "לו", "טהרה", "יש", "לו", "טומאה", "וכל", "שאין", "לו", "טהרה", "אין", "לו", "טומאה"]

def words : List String := paragraph1 ++ paragraph2
abbrev impurity4021 (purifiable : Bool) : Bool := purifiable

theorem textualCase  :
    ((words.drop 25).take 9 = ["במי", "שיש", "לו", "קהל", "יצא", "זה", "שאין", "לו", "קהל"]) ∧
    (impurity4021 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 52).take 7 = ["כל", "שיש", "לו", "טהרה", "יש", "לו", "טומאה"]) ∧
    (impurity4021 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileHasNoImpurity
