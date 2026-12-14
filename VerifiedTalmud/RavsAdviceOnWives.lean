import VerifiedTalmud.Catalog
/-! 113a:2–3. Rav tells Rav Asi to add one more. The saying prices a hundred gourds at one zuz. -/
namespace Talmud.RavsAdviceOnWives
open Catalog

def paragraph2 : List String := ["(וא\"ל)", "רב", "לרב", "אסי", "לא", "תדור", "במתא", "דלא", "צניף", "בה", "סוסיא", "ולא", "נבח", "בה", "כלבא", "ואל", "תדור", "בעיר", "דריש", "מתא", "אסיא", "ולא", "תנסיב", "תרתי", "אי", "נסבת", "תרתי", "נסיב", "תלת"]
def paragraph3 : List String := ["א\"ל", "רב", "לרב", "כהנא", "הפוך", "בנבילתא", "ולא", "תיפוך", "במילי", "פשוט", "נבילתא", "בשוקא", "ושקיל", "אגרא", "ולא", "תימא", "כהנא", "אנא", "וגברא", "רבא", "אנא", "וסניא", "בי", "מלתא", "סלקת", "לאיגרא", "שירותך", "בהדך", "מאה", "קרי", "במתא", "בזוזא", "תותי", "כנפיך", "ניהוו"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «rav-assi» then decide ((words.drop 3).take 1 = ["אסי"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 24).take 5 = ["אי", "נסבת", "תרתי", "נסיב", "תלת"]) ∧
    (w = 2 → w + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 57).take 4 = ["מאה", "קרי", "במתא", "בזוזא"]) ∧
    (g = 100 → 2 * g = 200) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavsAdviceOnWives
