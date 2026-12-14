import VerifiedTalmud.Catalog
/-! 71a:11–13. “The one who sends and the one who burns” are joined: as the sending comes first, so the burning; the flags mark each as early. It must stand alive only until the atonement, which is the placing of the blood, and no longer; once the blood is placed it need not wait. -/
namespace Talmud.SenderAndBurnerBeforeReading
open Catalog

def paragraph11 : List String := ["אמר", "אביי", "אמר", "קרא", "והמשלח", "והשורף", "מה", "משלח", "דמעיקרא", "אף", "שורף", "דמעיקרא"]
def paragraph12 : List String := ["אדרבה", "מה", "שורף", "דהשתא", "אף", "משלח", "דהשתא"]
def paragraph13 : List String := ["והמשלח", "דמעיקרא", "משמע", "רבא", "אמר", "אמר", "קרא", "(ויקרא", "טז,", "י)", "יעמד", "חי", "עד", "מתי", "יהא", "זקוק", "לעמוד", "חי", "עד", "שעת", "כפרה", "ואימתי", "שעת", "כפרה", "בשעת", "מתן", "דמים", "ותו", "לא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev sameTime (sendEarly burnEarly : Bool) : Bool := sendEarly == burnEarly
abbrev mustLive (bloodGiven atonementDone : Bool) : Bool := !(bloodGiven || atonementDone)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 22).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["מה", "משלח", "דמעיקרא", "אף", "שורף", "דמעיקרא"]) ∧
    (sameTime true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 8 = ["ואימתי", "שעת", "כפרה", "בשעת", "מתן", "דמים", "ותו", "לא"]) ∧
    (mustLive true a = false ∧ mustLive false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SenderAndBurnerBeforeReading
