import VerifiedTalmud.Catalog
/-! 53b:9–10. Consider only the proposed agency inference from expressed willingness and subsequent worship. Compare calf alone with broader assent. Hold subsequent worship fixed. -/
namespace Talmud.ConsentInTheBrickAnalogy
open Catalog

def paragraph9 : List String := ["אלא", "מדפלחו", "ישראל", "לעגל", "גלו", "אדעתייהו", "דניחא", "להו", "בעבודת", "כוכבים", "וכי", "אתו", "עובדי", "כוכבים", "שליחותא", "דידהו", "עבדי", "ה\"נ", "ישראל", "שזקף", "לבינה", "גליא", "דעתיה", "דניחא", "ליה", "בעבודת", "כוכבים", "וכי", "אתא", "עובד", "כוכבים", "ופלח", "לה", "שליחותא", "דידיה", "קעביד"]
def paragraph10 : List String := ["ודלמא", "בעגל", "הוא", "דניחא", "להו", "במידי", "אחרינא", "לא", "אמר", "קרא", "(שמות", "לב,", "ד)", "אלה", "אלהיך", "ישראל", "מלמד", "שאיוו", "לאלוהות", "הרבה"]

def words : List String := paragraph9 ++ paragraph10
abbrev agency (assent worship : Bool) := assent && worship
abbrev reaches (plural same : Bool) := plural || same

theorem textualCase (w : Bool) :
    ((words.drop 18).take 5 = ["ישראל", "שזקף", "לבינה", "גליא", "דעתיה"] ∧
     (words.drop 33).take 3 = ["שליחותא", "דידיה", "קעביד"]) ∧
    (agency true w = w ∧ agency false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    ((words.drop 37).take 7 = ["בעגל", "הוא", "דניחא", "להו", "במידי", "אחרינא", "לא"] ∧
     (words.drop 52).take 4 = ["מלמד", "שאיוו", "לאלוהות", "הרבה"]) ∧
    (agency (reaches true s) true ≠ agency (reaches false s) true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConsentInTheBrickAnalogy
