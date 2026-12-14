import VerifiedTalmud.Catalog
/-! 28a:23–24. The first flag marks unbroken study, the second a moment of silence. The cedar cracked, he fell silent, and the angel took him. The first flag marks righteousness, the second a disguise. The angel could not approach him until he came as a poor man. -/
namespace Talmud.AngelOfDeathAndTheStudyHall
open Catalog

def paragraph23 : List String := ["רב", "חסדא", "לא", "הוה", "יכיל", "ליה", "דלא", "הוה", "שתיק", "פומיה", "מגירסא", "סליק", "יתיב", "בארזא", "דבי", "רב", "פקע", "ארזא", "ושתק", "ויכיל", "ליה"]
def paragraph24 : List String := ["ר'", "חייא", "לא", "הוה", "מצי", "למיקרבא", "ליה", "יומא", "חד", "אידמי", "ליה", "כעניא", "אתא", "טריף", "אבבא", "א\"ל", "אפיק", "לי", "ריפתא", "אפיקו", "ליה", "א\"ל", "ולאו", "קא", "מרחם", "מר", "אעניא", "אההוא", "גברא", "אמאי", "לא", "קא", "מרחם", "מר", "גלי", "ליה", "אחוי", "ליה", "שוטא", "דנורא", "אמצי", "ליה", "נפשיה:"]

def words : List String := paragraph23 ++ paragraph24
abbrev canTake (studying silenced : Bool) := !studying || silenced
abbrev approaches (righteous disguised : Bool) := !righteous || disguised

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "לא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 22).take 4 = ["חייא", "לא", "הוה", "מצי"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 16).take 5 = ["פקע", "ארזא", "ושתק", "ויכיל", "ליה"]) ∧
    (canTake true false = false ∧ canTake true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 30).take 3 = ["אידמי", "ליה", "כעניא"]) ∧
    (approaches true false = false ∧ approaches true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AngelOfDeathAndTheStudyHall
