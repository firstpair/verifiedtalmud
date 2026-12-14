import VerifiedTalmud.Catalog
/-! 4b:12–14. The first flag chooses Rabbi Yosei’s view; the second marks the watchman’s wage as against the price of cheap reeds. The first tanna charges only the watchman’s wage. The first tanna charges only the fourth side; Rabbi Yosei charges the first, second and third sides as well. -/
namespace Talmud.PartitionsAndTheWatchmansWage
open Catalog

def paragraph12 : List String := ["אלא", "לחייא", "בר", "רב", "דאמר", "הכל", "לפי", "דמי", "קנים", "בזול", "מאי", "איכא", "בין", "ת\"ק", "לר'", "יוסי", "אי", "דמי", "קנים", "בזול", "לא", "קיהיב", "ליה", "מאי", "קיהיב", "ליה"]
def paragraph13 : List String := ["אי", "בעית", "אימא", "אגר", "נטירא", "איכא", "בינייהו", "תנא", "קמא", "סבר", "אגר", "נטירא", "אין", "דמי", "קנים", "בזול", "לא", "ורבי", "יוסי", "סבר", "דמי", "קנים", "בזול"]
def paragraph14 : List String := ["ואי", "בעית", "אימא", "ראשונה", "שניה", "ושלישית", "איכא", "בינייהו", "ת\"ק", "סבר", "רביעית", "הוא", "דיהיב", "ליה", "אבל", "ראשונה", "שניה", "ושלישית", "לא", "יהיב", "ליה", "ור'", "יוסי", "סבר", "ראשונה", "שנייה", "ושלישית", "נמי", "יהיב", "ליה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev paysFor (yoseView watchmanItem : Bool) := if yoseView then !watchmanItem else watchmanItem
abbrev sidesPaid (yoseView : Bool) : Nat := if yoseView then 4 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 1).take 4 = ["לחייא", "בר", "רב", "דאמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 43).take 4 = ["ורבי", "יוסי", "סבר", "דמי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 33).take 10 = ["תנא", "קמא", "סבר", "אגר", "נטירא", "אין", "דמי", "קנים", "בזול", "לא"]) ∧
    (paysFor false w = w ∧ paysFor true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 59).take 6 = ["רביעית", "הוא", "דיהיב", "ליה", "אבל", "ראשונה"]) ∧
    (sidesPaid false = 1 ∧ sidesPaid true = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartitionsAndTheWatchmansWage
