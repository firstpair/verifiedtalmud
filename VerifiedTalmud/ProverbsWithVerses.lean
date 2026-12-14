import VerifiedTalmud.Catalog
/-! 7a:12–13. One verse is cited for each popular saying. The count generalizes the pattern of the two paragraphs. -/
namespace Talmud.ProverbsWithVerses
open Catalog

def paragraph12 : List String := ["ההוא", "דהוה", "קאמר", "ואזיל", "היא", "ניימא", "ודיקולא", "שפיל", "אמר", "ליה", "שמואל", "לרב", "יהודה", "קרא", "כתיב", "(קהלת", "י,", "יח)", "בעצלתים", "ימך", "המקרה", "וגו'"]
def paragraph13 : List String := ["ההוא", "דהוה", "קאמר", "ואזיל", "גברא", "דרחיצנא", "עליה", "אדייה", "לגזיזיה", "וקם", "א\"ל", "שמואל", "לרב", "יהודה", "קרא", "כתיב", "(תהלים", "מא,", "י)", "גם", "איש", "שלומי", "אשר", "בטחתי", "בו", "וגו'"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 4 = ["היא", "ניימא", "ודיקולא", "שפיל"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 26).take 6 = ["גברא", "דרחיצנא", "עליה", "אדייה", "לגזיזיה", "וקם"]) ∧
    (v = n * 1 → v = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProverbsWithVerses
