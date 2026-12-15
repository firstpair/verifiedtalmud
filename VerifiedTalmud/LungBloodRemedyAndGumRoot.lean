import VerifiedTalmud.Catalog
/-! 69a:10–12. Seven fistfuls of beets, seven of leeks, five of perida, three of lentils, one of cumin and one of ḥavlei are cooked together; the count models only these listed quantities. The first flag says the plant is Spanish chamomile, the second that its root is used. Chamomile itself is like mamru (rank one either way), and only the chamomile root ranks above it. Rabba bar Rav Huna gives the tooth remedy in the preceding paragraph. -/
namespace Talmud.LungBloodRemedyAndGumRoot
open Catalog

def paragraph10 : List String := ["אמר", "מר", "אי", "מריאה", "קאתי", "אית", "ליה", "תקנתא", "מאי", "תקנתיה", "ליתי", "שבעה", "כוני", "מפירמא", "דסילקא", "ושבעה", "כוני", "פירמא", "דכרתי", "וחמשה", "כוני", "פרידא", "ותלתא", "כוני", "דטלפחי", "וכונא", "דכמונא", "וכונא", "דחבלי", "וכנגדן", "כנתא", "פטירתא", "וליבשיל", "וליכול", "ולישתי", "אבתריה", "שיכרא", "חריפא", "דטבת"]
def paragraph11 : List String := ["לככא", "אמר", "רבה", "בר", "רב", "הונא", "ליתי", "תומא", "יחידאה", "ונימרסיה", "במישחא", "ומילחא", "ונתביה", "אטופראי", "דאליונא", "דההוא", "גיסא", "דכייב", "ליה", "ונהדר", "ליה", "גדנפא", "דלישא", "וניזדהר", "לבישריה", "דקשי", "לחיורא"]
def paragraph12 : List String := ["לחינכי", "אמר", "רבי", "יוחנן", "חומתי", "כי", "ממרו", "ועיקרא", "דחומתי", "עדיף", "מממרו", "ונינקוט", "בפומיה", "הני", "לאוקומי", "לבשולי", "לייתי", "פארי", "דריש", "נפייא", "וטלפחי", "בעפרייהו", "ושובלילתא", "וחומרתא", "דכשותא", "ונינקוט", "כאמגוזא", "בפומיה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fistfuls (beets leeks perida lentils cumin hevlei : Nat) : Nat := beets + leeks + perida + lentils + cumin + hevlei
abbrev gumRank (chamomile root : Bool) : Nat := if chamomile && root then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 40).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 67).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 5 = ["ליתי", "שבעה", "כוני", "מפירמא", "דסילקא"]) ∧
    (fistfuls 7 7 5 3 1 1 = 24 ∧ fistfuls 7 7 5 3 1 n = 23 + n) := by
  refine ⟨by decide, ?_⟩
  unfold fistfuls
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 73).take 4 = ["ועיקרא", "דחומתי", "עדיף", "מממרו"]) ∧
    (gumRank true true = 2 ∧ gumRank false r = gumRank true false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LungBloodRemedyAndGumRoot
