import VerifiedTalmud.Catalog
/-! 117a:1–4. The flag says whether the tenant accepted any upper story by name. The two readings give different answers, and it stands unresolved. -/
namespace Talmud.TwoUpperStories
open Catalog

def paragraph1 : List String := ["כשהוא", "דר", "לבדו", "הוא", "דר", "כדמעיקרא", "או", "דלמא", "שניהם", "דרין", "דא\"ל", "אדעתא", "לאפקינן", "לא", "אגרי", "לך"]
def paragraph2 : List String := ["אם", "תמצא", "לומר", "שניהם", "דרין", "בו", "כשהוא", "משתמש", "דרך", "פתחים", "משתמש", "או", "דרך", "גגין", "משתמש", "מי", "אמר", "כדמעיקרא", "מה", "מעיקרא", "דרך", "גגין", "השתא", "נמי", "דרך", "גגין", "או", "דלמא", "מצי", "אמר", "ליה", "עלייה", "קבילי", "עלאי", "עלייה", "וירידה", "לא", "קבילי", "עלאי"]
def paragraph3 : List String := ["אם", "תמצא", "לומר", "מצי", "אמר", "ליה", "עלייה", "וירידה", "לא", "קבילי", "עלאי", "שתי", "עליות", "זו", "על", "גב", "זו", "מהו", "איפחית", "עליונה", "נחית", "ודר", "בתחתונה", "איפחית", "תחתונה", "מהו", "למיסלק", "לגמרי", "בעליונה"]
def paragraph4 : List String := ["מי", "אמרינן", "דא\"ל", "שם", "עלייה", "קבילית", "עלך", "או", "דלמא", "חד", "עלייה", "קביל", "עליה", "שתי", "עליות", "לא", "קביל", "עליה", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev mayMove2256 (anyUpper : Bool) := anyUpper

theorem textualCase  :
    ((words.drop 84).take 7 = ["מי", "אמרינן", "דא\"ל", "שם", "עלייה", "קבילית", "עלך"]) ∧
    (mayMove2256 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 91).take 12 = ["או", "דלמא", "חד", "עלייה", "קביל", "עליה", "שתי", "עליות", "לא", "קביל", "עליה", "תיקו:"]) ∧
    (mayMove2256 false = false ∧ mayMove2256 true ≠ mayMove2256 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoUpperStories
