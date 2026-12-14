import VerifiedTalmud.Catalog
/-! 22b:13–14. The first flag marks bowing with arms and legs stretched out, the second a stone floor. Ulla: the Torah forbids only full prostration on stone. The first flag marks Rav’s custom of full prostration, the second a stone floor where he stood. He would not change his custom, so on a stone floor he moved aside. -/
namespace Talmud.RavsProstrationAndUlla
open Catalog

def paragraph13 : List String := ["וליזיל", "לגבי", "ציבורא", "ולינפול", "על", "אפיה", "לא", "בעי", "למיטרח", "ציבורא", "ואיבעית", "אימא", "רב", "פישוט", "ידים", "ורגלים", "הוה", "עביד", "וכדעולא", "דאמר", "עולא", "לא", "אסרה", "תורה", "אלא", "פישוט", "ידים", "ורגלים", "בלבד"]
def paragraph14 : List String := ["וליפול", "על", "אפיה", "ולא", "ליעביד", "פישוט", "ידים", "ורגלים", "לא", "משני", "ממנהגיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbiddenBowing (stretched stoneFloor : Bool) := stretched && stoneFloor
abbrev stepsAside (custom stoneHere : Bool) := custom && stoneHere

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 19).take 2 = ["דאמר", "עולא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 21).take 8 = ["לא", "אסרה", "תורה", "אלא", "פישוט", "ידים", "ורגלים", "בלבד"]) ∧
    (forbiddenBowing true true = true ∧ forbiddenBowing false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 37).take 3 = ["לא", "משני", "ממנהגיה"]) ∧
    (stepsAside true true = true ∧ stepsAside false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavsProstrationAndUlla
