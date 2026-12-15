import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:12–14. Grades: 3 best, 2 superior, 1 intermediate; the best land (3) was flooded so the top is now 2. Rav Pappa reads the promise of superior land literally. Rav Aḥa of Difti (to Ravina) reads the promise relative to the seller’s top grade: with the best flooded, the superior land takes its place and the buyer gets the grade below it. -/
namespace Talmud.BestLandFloodedBeforeTheBuyerCollected
open Catalog

def paragraph12 : List String := ["ההוא", "גברא", "דזבין", "ליה", "ארעא", "לחבריה", "באחריות", "א\"ל", "אי", "טרפו", "ליה", "מנאי", "מגבית", "לי", "מעידי", "עידית", "דאית", "לך", "אמר", "ליה", "מעידי", "עידית", "לא", "מגבינא", "לך", "דבעינן", "למיקם", "קמאי", "אלא", "מגבינא", "לך", "מעידית", "אחרים", "דאית", "לי", "לסוף", "טרפוה", "מיניה", "אתא", "בדקא", "שקיל", "לעידי", "עידית"]
def paragraph13 : List String := ["סבר", "רב", "פפא", "למימר", "מעידית", "א\"ל", "והא", "קיימא"]
def paragraph14 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "ולימא", "ליה", "כי", "אמרי", "לך", "אנא", "מגבינא", "לך", "דהוה", "עידי", "עידית", "קיימא", "השתא", "קיימא", "ליה", "עידית", "במקום", "עידי", "עידית"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev collectGrade (p : Person) (top : Nat) : Nat := if p = «rav-pappa» then 2 else top - 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 44).take 2 = ["רב", "פפא"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 52).take 3 = ["רב", "אחא", "מדפתי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 43).take 5 = ["סבר", "רב", "פפא", "למימר", "מעידית"]) ∧
    (collectGrade «rav-pappa» 2 = 2 ∧ collectGrade «rav-pappa» 3 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 68).take 7 = ["השתא", "קיימא", "ליה", "עידית", "במקום", "עידי", "עידית"]) ∧
    (collectGrade «rav-aha-of-difti» 3 = 2 ∧ collectGrade «rav-aha-of-difti» 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BestLandFloodedBeforeTheBuyerCollected
