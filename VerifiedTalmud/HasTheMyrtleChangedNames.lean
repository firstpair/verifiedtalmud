import VerifiedTalmud.Catalog
/-! 30b:5. Compare a change through required irreversible work with a new designation. Hold the vocabulary fixed. Both dispensability and reversibility independently block the work argument. Compare a genuinely new name with use of an already available synonym as in the reply. Hold the work reversible. The model tests just these proposed grounds for acquisition. -/
namespace Talmud.HasTheMyrtleChangedNames
open Catalog

def words : List String := ["וליקניוה", "בשינוי", "השם", "דמעיקרא", "הוה", "ליה", "אסא", "והשתא"]
def context30bp3 : List String := ["וליקניוה", "בשינוי", "מעשה", "קא", "סבר", "לולב", "אין", "צריך", "אגד"]
def context30bp4 : List String := ["ואם", "תמצי", "לומר", "לולב", "צריך", "אגד", "שינוי", "החוזר", "לברייתו", "הוא", "ושינוי", "החוזר", "לברייתו", "לא", "שמיה", "שינוי"]
def context31ap1 : List String := ["הושענא", "מעיקרא", "נמי", "לאסא", "הושענא", "קרו", "ליה"]


def changed (binding needed undoable : Bool) (before after : List String) :=
  (binding && needed && !undoable) || after.any (fun s => !before.contains s)

theorem reversibleChange (b n u : Bool) :
    ((context30bp3.drop 5).take 4 = ["לולב", "אין", "צריך", "אגד"] ∧
     (context30bp4.drop 6).take 4 = ["שינוי", "החוזר", "לברייתו", "הוא"] ∧
     (words.drop 0).take 3 = ["וליקניוה", "בשינוי", "השם"]) ∧
    (changed b n u ["אסא"] ["אסא"] = false ↔ b = false ∨ n = false ∨ u = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> cases u <;> decide

theorem oldSynonym (b n : Bool) :
    ((context30bp4.drop 6).take 4 = ["שינוי", "החוזר", "לברייתו", "הוא"] ∧
     (context31ap1.drop 0).take 7 = ["הושענא", "מעיקרא", "נמי", "לאסא", "הושענא", "קרו", "ליה"] ∧
     (words.drop 3).take 5 = ["דמעיקרא", "הוה", "ליה", "אסא", "והשתא"]) ∧
    (changed b n true ["אסא","הושענא"] ["הושענא"] = false ∧ changed b n true ["אסא"] ["הושענא"] = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

end Talmud.HasTheMyrtleChangedNames
