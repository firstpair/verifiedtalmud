import VerifiedTalmud.Catalog
/-! 15b:12. In Rav Yehuda’s reply to Shmuel, each of the three clauses of the Isaiah quotation occurs again at the head of its own explanation, in the same order. The number three hundred occurs in the explanation of the last clause. The two questions beginning with the same words for the scribe receive distinct explanations. The first concerns counting letters. The longer question about towers leads into the laws of the tower. -/
namespace Talmud.ThreeHundredLawsOfTheTower
open Catalog

def words : List String := ["אשכחיה", "שמואל", "לרב", "יהודה", "דתלי", "בעיברא", "דדשא", "וקא", "בכי", "א\"ל", "שיננא", "מאי", "קא", "בכית", "א\"ל", "מי", "זוטרא", "מאי", "דכתיב", "בהו", "ברבנן", "(ישעיהו", "לג,", "יח)", "איה", "סופר", "איה", "שוקל", "איה", "סופר", "את", "המגדלים", "איה", "סופר", "שהיו", "סופרים", "כל", "אותיות", "שבתורה", "איה", "שוקל", "שהיו", "שוקלים", "קלין", "וחמורין", "שבתורה", "איה", "סופר", "את", "המגדלים", "שהיו", "שונין", "ג'", "מאות", "הלכות", "במגדל", "הפורח", "באויר"]

def whereQuestions := (List.range words.length).filter fun i => words[i]? == some "איה"

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 1 = ["שמואל"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 8 = ["איה", "סופר", "איה", "שוקל", "איה", "סופר", "את", "המגדלים"] ∧
     (words.drop 50).take 5 = ["שהיו", "שונין", "ג'", "מאות", "הלכות"]) ∧
    (whereQuestions = [24,26,28,32,39,46] ∧ (words.drop 24).take 8 = (words.drop 32).take 2 ++ (words.drop 39).take 2 ++ (words.drop 46).take 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 36).take 3 = ["כל", "אותיות", "שבתורה"] ∧
     (words.drop 43).take 3 = ["קלין", "וחמורין", "שבתורה"] ∧
     (words.drop 54).take 4 = ["הלכות", "במגדל", "הפורח", "באויר"]) ∧
    ((words.drop 32).take 2 = (words.drop 46).take 2 ∧ (words.drop 34).take 5 ≠ (words.drop 50).take 5 ∧ words.length - 50 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHundredLawsOfTheTower
