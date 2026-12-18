import VerifiedTalmud.Catalog
/-! 57a:1–2. The flag says whether Israel is impure. Even when impure. -/
namespace Talmud.DwellingAmidTheirImpurity
open Catalog

def paragraph1 : List String := ["השתא", "ברי", "טמאים", "אתון", "דכתיב", "(איכה", "א,", "ט)", "טומאתה", "בשוליה", "אמר", "ליה", "תא", "חזי", "מה", "כתיב", "בהו", "(ויקרא", "טז,", "טז)", "השוכן", "אתם", "בתוך", "טומאתם", "אפילו", "בזמן", "שהן", "טמאין", "שכינה", "שרויה", "בינהן"]
def paragraph2 : List String := ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"]

def words : List String := paragraph1 ++ paragraph2
abbrev presence3217 (impure : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["השתא", "ברי", "טמאים", "אתון"]) ∧
    (presence3217 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 7 = ["אפילו", "בזמן", "שהן", "טמאין", "שכינה", "שרויה", "בינהן"]) ∧
    (presence3217 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DwellingAmidTheirImpurity
