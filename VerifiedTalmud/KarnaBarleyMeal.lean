import VerifiedTalmud.Catalog
/-! 108a:8–9. Count barley bread, the fish dish and beer once each, as the sentence lists them. One is spoken to Karna on hearing his name and one follows Shmuel’s treatment of Rav. The model only counts them. -/
namespace Talmud.KarnaBarleyMeal
open Catalog

def paragraph8 : List String := ["א\"ל", "מאי", "שמך", "קרנא", "א\"ל", "יהא", "רעוא", "דתיפוק", "ליה", "קרנא", "בעיניה"]
def paragraph9 : List String := ["לסוף", "עייליה", "שמואל", "לביתיה", "אוכליה", "נהמא", "דשערי", "וכסא", "דהרסנא", "ואשקייה", "שיכרא", "ולא", "אחוי", "ליה", "בית", "הכסא", "כי", "היכי", "דלישתלשל", "לייט", "רב", "ואמר", "מאן", "דמצערן", "לא", "לוקמוה", "ליה", "בני", "וכן", "הוה:"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «karna» then decide ((words.drop 3).take 1 = ["קרנא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 30).take 2 = ["לייט", "רב"]) else
  false

theorem textualCase (b f d : Nat) :
    (inPassage «karna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["אוכליה", "נהמא", "דשערי", "וכסא", "דהרסנא", "ואשקייה", "שיכרא"]) ∧
    (b = 1 → f = 1 → d = 1 → b + f + d = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k s : Nat) :
    (inPassage «karna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["יהא", "רעוא", "דתיפוק", "ליה", "קרנא", "בעיניה"] ∧
     (words.drop 30).take 3 = ["לייט", "רב", "ואמר"]) ∧
    (k = 1 → s = 1 → k + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KarnaBarleyMeal
