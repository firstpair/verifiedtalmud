import VerifiedTalmud.Catalog
/-! 2b:5–7. The first coordinate records the fasting interpretation and the second the possibility of paying another’s offerings. Keep the abbreviated utterance fixed. Combine visible context with intention to undertake the vow personally. -/
namespace Talmud.ShmuelOnPassingNaziritesAndIntention
open Catalog

def paragraph5 : List String := ["לימא", "קסבר", "שמואל", "ידים", "שאינן", "מוכיחות", "לא", "הוויין", "ידים", "אמרי", "בזמן", "שנזיר", "עובר", "לפניו", "ליכא", "לספוקא", "במילתא", "אחרינא", "אבל", "ודאי", "אין", "הנזיר", "עובר", "לפניו", "אמרינן", "דלמא", "אהא", "בתענית", "קאמר"]
def paragraph6 : List String := ["ודלמא", "לפוטרו", "מן", "קרבנותיו", "קאמר", "דקאמר", "בלבו"]
def paragraph7 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "בעינן", "פיו", "ולבו", "שוין", "קמ\"ל:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev alternatives (passing innerVow : Bool) := (!passing, passing && !innerVow)
abbrev resolved (passing innerVow : Bool) := alternatives passing innerVow = (false,false)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["בזמן", "שנזיר", "עובר", "לפניו"] ∧
     (words.drop 25).take 4 = ["דלמא", "אהא", "בתענית", "קאמר"]) ∧
    ((alternatives p false).1 = !p ∧ (alternatives true false).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 7 = ["ודלמא", "לפוטרו", "מן", "קרבנותיו", "קאמר", "דקאמר", "בלבו"] ∧
     (words.drop 40).take 7 = ["מהו", "דתימא", "בעינן", "פיו", "ולבו", "שוין", "קמ\"ל:"]) ∧
    (resolved p i ↔ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.ShmuelOnPassingNaziritesAndIntention
