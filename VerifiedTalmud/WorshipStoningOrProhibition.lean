import VerifiedTalmud.Catalog
/-! 60b:1–2. The flag says whether the act is a service. A prohibition only. -/
namespace Talmud.WorshipStoningOrProhibition
open Catalog

def paragraph1 : List String := ["מתני׳", "העובד", "עבודת", "כוכבים", "אחד", "העובד", "ואחד", "המזבח", "ואחד", "המקטר", "ואחד", "המנסך", "ואחד", "המשתחוה", "ואחד", "המקבלו", "עליו", "לאלוה", "והאומר", "לו", "אלי", "אתה"]
def paragraph2 : List String := ["אבל", "המגפף", "והמנשק", "והמכבד", "והמרבץ", "והמרחץ", "והסך", "והמלביש", "והמנעיל", "עובר", "בלא", "תעשה", "הנודר", "בשמו", "והמקיים", "בשמו", "עובר", "בלא", "תעשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev stoned3153 (service : Bool) : Bool := service

theorem textualCase  :
    ((words.drop 0).take 10 = ["מתני׳", "העובד", "עבודת", "כוכבים", "אחד", "העובד", "ואחד", "המזבח", "ואחד", "המקטר"]) ∧
    (stoned3153 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["אבל", "המגפף", "והמנשק", "והמכבד", "והמרבץ"]) ∧
    (stoned3153 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorshipStoningOrProhibition
