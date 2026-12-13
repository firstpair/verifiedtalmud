import VerifiedTalmud.Catalog
import VerifiedTalmud.JosephWithinCamp
/-! 20b:11. The introductory words identify the Levite camp. The remaining twenty-one words are precisely the earlier argument from Moses carrying Joseph’s bones. The first “with him” closes the quotation. The second opens the explanation “within his enclosure.” The earlier locations translate to adjacent positions here. -/
namespace Talmud.JosephAndTheLeviteCamp
open Catalog

def words : List String := ["והתניא", "טמא", "מת", "מותר", "ליכנס", "למחנה", "לויה", "ולא", "טמא", "מת", "בלבד", "אמרו", "אלא", "אפילו", "מת", "עצמו", "שנאמר", "(שמות", "יג,", "יט)", "ויקח", "משה", "את", "עצמות", "יוסף", "עמו", "עמו", "במחיצתו"]

def excerpt := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 21).take 1 = ["משה"]) else
  if p = «joseph» then decide ((words.drop 24).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 1).take 6 = ["טמא", "מת", "מותר", "ליכנס", "למחנה", "לויה"] ∧
     (words.drop 13).take 3 = ["אפילו", "מת", "עצמו"] ∧
     (words.drop 20).take 6 = ["ויקח", "משה", "את", "עצמות", "יוסף", "עמו"]) ∧
    (excerpt = JosephWithinCamp.words ∧ excerpt.length = 21 ∧ (words.take 7).getLast? = some "לויה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 25).take 3 = ["עמו", "עמו", "במחיצתו"]) ∧
    (excerpt = JosephWithinCamp.words ∧ (JosephWithinCamp.atWords ["עמו"]).map (· + 7) = [25,26] ∧ (words.drop 26) = ["עמו","במחיצתו"]) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_, by decide⟩
  rw [JosephWithinCamp.boundary.2.2.1]
  rfl

end Talmud.JosephAndTheLeviteCamp
