import VerifiedTalmud.Catalog
/-! 110a:18–20. The number is the size of the offering and the flag marks intent for the sake of Heaven. “A pleasing aroma” is said of the ox, the bird and the meal offering: much or little is alike, provided one directs his heart to Heaven. The flags mark that God needs food and that the offering serves the offerers’ will. God does not hunger; they sacrifice for their own will, not his. -/
namespace Talmud.EveryOfferingToHeavenAlike
open Catalog

def paragraph18 : List String := ["ונאמר", "בשור", "הגס", "(ויקרא", "א,", "ט)", "אשה", "ריח", "ניחוח", "ובעוף", "הדק", "(ויקרא", "א,", "ט)", "אשה", "ריח", "ניחוח", "ובמנחה", "(ויקרא", "ב,", "ב)", "אשה", "ריח", "ניחוח", "לומר", "לך", "אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "את", "לבו", "לשמים"]
def paragraph19 : List String := ["ושמא", "תאמר", "לאכילה", "הוא", "צריך", "תלמוד", "לאמר", "(תהלים", "נ,", "יב)", "אם", "ארעב", "לא", "אומר", "לך", "כי", "לי", "תבל", "ומלואה", "ונאמר", "(תהלים", "נ,", "י)", "כי", "לי", "כל", "חיתו", "יער", "בהמות", "בהררי", "אלף", "ידעתי", "כל", "עוף", "הרים", "וזיז", "שדי", "עמדי", "האוכל", "בשר", "אבירים", "ודם", "עתודים", "אשתה"]
def paragraph20 : List String := ["לא", "אמרתי", "אליכם", "זבחו", "כדי", "שתאמר", "אעשה", "רצונו", "ויעשה", "רצוני", "לא", "לרצוני", "אתם", "זובחים", "אלא", "לרצונכם", "אתם", "זובחים", "שנאמר", "(ויקרא", "יט,", "ה)", "לרצונכם", "תזבחהו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev pleasing (amount : Nat) (forHeaven : Bool) : Bool := forHeaven && decide (0 < amount)
abbrev serves (godNeedsFood offerersWill : Bool) : Bool := !godNeedsFood && offerersWill

theorem textualCase (n : Nat) :
    ((words.drop 26).take 9 = ["אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "את", "לבו", "לשמים"]) ∧
    (pleasing 1 true = pleasing 100 true ∧ pleasing (n + 1) false = false) := by
  refine ⟨by decide, ?_⟩
  simp [pleasing]

theorem consequence (w : Bool) :
    ((words.drop 89).take 6 = ["לא", "לרצוני", "אתם", "זובחים", "אלא", "לרצונכם"]) ∧
    (serves false true = true ∧ serves true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EveryOfferingToHeavenAlike
