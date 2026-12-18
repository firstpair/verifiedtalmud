import VerifiedTalmud.Catalog
/-! 23a:8–10. Rav identifies the great ship. Count person-months assuming each listed worker remains throughout the reported period. This compares the accounts without equating their output. Use equal units of weight for coral and silver. Apply the reported two-for-one exchange separately and jointly. -/
namespace Talmud.TheTwoCrewCountsForTheCoralShip
open Catalog

def paragraph8 : List String := ["וצי", "אדיר", "לא", "יעברנו", "אמר", "רב", "זו", "בורני", "גדולה"]
def paragraph9 : List String := ["היכי", "עבדו", "מייתו", "שית", "אלפי", "גברי", "בתריסר", "ירחי", "שתא", "ואמרי", "לה", "תריסר", "אלפי", "גברי", "בשיתא", "ירחי", "שתא", "וטעני", "לה", "חלא", "עד", "דשכנא", "ונחית", "בר", "אמוראי", "וקטר", "אטוני", "דכיתנא", "בכסיתא", "וקטר", "להו", "בספינתא", "ונטלי", "חלא", "ושדו", "לבראי", "וכמה", "דמדליא", "עקרא", "ומתיא"]
def paragraph10 : List String := ["ומחליף", "על", "חד", "תרין", "בכספא", "תלת", "פרוותא", "הויין", "תרתי", "בי", "ארמאי", "וחדא", "דבי", "פרסאי", "דבי", "ארמאי", "מסקן", "כסיתא", "דבי", "פרסאי", "מסקן", "מרגנייתא", "ומקרייא", "פרוותא", "דמשמהיג"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev effort1361 (crew months : Nat) := crew * months
abbrev silver1361 (coral : Nat) := 2 * coral

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "זו", "בורני", "גדולה"] ∧
     (words.drop 12).take 6 = ["שית", "אלפי", "גברי", "בתריסר", "ירחי", "שתא"] ∧
     (words.drop 20).take 6 = ["תריסר", "אלפי", "גברי", "בשיתא", "ירחי", "שתא"]) ∧
    (effort1361 6000 12 = 72000 ∧ effort1361 12000 6 = effort1361 6000 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 49).take 5 = ["ומחליף", "על", "חד", "תרין", "בכספא"]) ∧
    (silver1361 (a+b) = silver1361 a + silver1361 b ∧ silver1361 a - silver1361 b = 2 * (a-b)) := by
  refine ⟨by decide, ?_⟩
  unfold silver1361
  omega

end Talmud.TheTwoCrewCountsForTheCoralShip
