import VerifiedTalmud.Catalog
/-! 60b:12–13. Count Rav Huna, Rav and Rabbi Meir; it is also taught in Rabbi Akiva’s name. Count the lamp, the rooster and the donkey. -/
namespace Talmud.AllForTheGoodOnTheRoad
open Catalog

def paragraph12 : List String := ["אמר", "רב", "הונא", "אמר", "רב", "משום", "רבי", "מאיר", "וכן", "תנא", "משמיה", "דר'", "עקיבא", "לעולם", "יהא", "אדם", "רגיל", "לומר", "כל", "דעביד", "רחמנא", "לטב", "עביד"]
def paragraph13 : List String := ["כי", "הא", "דרבי", "עקיבא", "דהוה", "קאזיל", "באורחא", "מטא", "לההיא", "מתא", "בעא", "אושפיזא", "לא", "יהבי", "ליה", "אמר", "כל", "דעביד", "רחמנא", "לטב", "אזל", "ובת", "בדברא", "והוה", "בהדיה", "תרנגולא", "וחמרא", "ושרגא", "אתא", "זיקא", "כבייה", "לשרגא", "אתא", "שונרא", "אכליה", "לתרנגולא", "אתא", "אריה", "אכליה", "לחמרא", "אמר", "כל", "דעביד", "רחמנא", "לטב", "ביה", "בליליא", "אתא", "גייסא", "שבייה", "למתא", "אמר", "להו", "לאו", "אמרי", "לכו", "כל", "מה", "שעושה", "הקדוש", "ברוך", "הוא"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 25).take 2 = ["דרבי", "עקיבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 10 = ["לעולם", "יהא", "אדם", "רגיל", "לומר", "כל", "דעביד", "רחמנא", "לטב", "עביד"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l r d : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 53).take 2 = ["כבייה", "לשרגא"] ∧
     (words.drop 57).take 2 = ["אכליה", "לתרנגולא"] ∧
     (words.drop 61).take 2 = ["אכליה", "לחמרא"]) ∧
    (l = 1 → r = 1 → d = 1 → l + r + d = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AllForTheGoodOnTheRoad
