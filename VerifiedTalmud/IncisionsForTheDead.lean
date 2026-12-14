import VerifiedTalmud.Catalog
/-! 20b:10–11. The first argument counts incisions, the second the dead mourned by each of them. “And an incision” makes each incision a separate count. “For the soul” makes him liable for each dead person: one incision over five dead also yields five counts. Rabbi Yose of the baraita is the Tanna. -/
namespace Talmud.IncisionsForTheDead
open Catalog

def paragraph10 : List String := ["והמשרט", "שריטה", "אחת", "וכו':", "ת\"ר", "(ויקרא", "יט,", "כח)", "ושרט", "יכול", "אפילו", "שרט", "על", "ביתו", "שנפל", "ועל", "ספינתו", "שטבעה", "בים", "ת\"ל", "(ויקרא", "יט,", "כח)", "לנפש", "אינו", "חייב", "אלא", "על", "המת", "בלבד", "ומנין", "למשרט", "חמש", "שריטות", "על", "מת", "אחד", "שהוא", "חייב", "על", "כל", "אחת", "ואחת", "ת\"ל", "ושרט", "לחייב", "על", "כל", "שריטה", "ושריטה"]
def paragraph11 : List String := ["רבי", "יוסי", "אומר", "מנין", "למשרט", "שריטה", "אחת", "על", "ה'", "מתים", "שהוא", "חייב", "על", "כל", "אחת", "ואחת", "ת\"ל", "לנפש", "לחייב", "על", "כל", "נפש", "ונפש"]

def words : List String := paragraph10 ++ paragraph11
abbrev lashes (incisions dead : Nat) : Nat := incisions * dead

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 50).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 7 = ["ומנין", "למשרט", "חמש", "שריטות", "על", "מת", "אחד"]) ∧
    (lashes 5 1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 68).take 5 = ["לחייב", "על", "כל", "נפש", "ונפש"]) ∧
    (lashes 1 5 = 5 ∧ lashes 1 5 = lashes 5 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncisionsForTheDead
