import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:15–16. They gathered ten and prayed before going out to the lecture. He prayed seated with the congregation and again standing at home. -/
namespace Talmud.GatheringTen
open Catalog

def paragraph15 : List String := ["מרימר", "ומר", "זוטרא", "הוו", "מכנפי", "בי", "עשרה", "בשבתא", "דרגלא", "ומצלו", "והדר", "נפקא", "לפרקא"]
def paragraph16 : List String := ["רב", "אשי", "מצלי", "בהדי", "צבורא", "ביחיד", "מיושב", "כי", "הוה", "אתי", "לביתיה", "הדר", "ומצלי", "מעומד", "אמרי", "ליה", "רבנן", "ולעביד", "מר", "כמרימר", "ומר", "זוטרא", "אמר", "להו", "טריחא", "לי", "מלתא", "ולעביד", "מר", "כאבוה", "דשמואל", "ולוי", "אמר", "להו", "לא", "חזינא", "להו", "לרבנן", "קשישי", "מינן", "דעבדי", "הכי:"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 0).take 1 = ["מרימר"]) else
  if p = «mar-zutra» then decide ((words.drop 2).take 1 = ["זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 42).take 2 = ["כאבוה", "דשמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     (words.drop 4).take 6 = ["מכנפי", "בי", "עשרה", "בשבתא", "דרגלא", "ומצלו"]) ∧
    (n = 9 → n < 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s t : Nat) :
    (inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     (words.drop 24).take 3 = ["הדר", "ומצלי", "מעומד"]) ∧
    (s = 1 → t = 1 → s + t = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GatheringTen
