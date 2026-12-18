import VerifiedTalmud.Catalog
/-! 15b:7–8. The flag says whether those who saw the First Temple were alive. The weeping drowned the shouting. -/
namespace Talmud.WeepingAndShouting
open Catalog

def paragraph7 : List String := ["ואיבעית", "אימא", "כי", "אקרובינהו", "להני", "חטאות", "אחיי", "אקרבינהו", "דכתיב", "(עזרא", "ג,", "יב)", "ורבים", "מהכהנים", "הלוים", "וראשי", "האבות", "הזקנים", "אשר", "ראו", "את", "הבית", "הראשון", "ביסדו", "זה", "הבית", "בוכים", "בקול", "גדול", "ורבים", "בתרועה"]
def paragraph8 : List String := ["ודילמא", "הנך", "מיעוטא", "לא", "מצית", "אמרת", "דכתיב", "(עזרא", "ג,", "יג)", "(ולא", "הכירו", "העם", "בתרועה", "ושמחה)", "לקול", "בכי", "העם"]

def words : List String := paragraph7 ++ paragraph8
abbrev majority2702 (alive : Bool) : Bool := alive

theorem textualCase  :
    ((words.drop 12).take 5 = ["ורבים", "מהכהנים", "הלוים", "וראשי", "האבות"]) ∧
    (majority2702 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 3 = ["לקול", "בכי", "העם"]) ∧
    (majority2702 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeepingAndShouting
