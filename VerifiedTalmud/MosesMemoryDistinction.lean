import VerifiedTalmud.Catalog
/-! 101a:12. Assume prior hearing. Identify exactly when present recollection is absent. Compare hearing and forgetting with never having heard. A test using only current memory gives the same result for both. -/
namespace Talmud.MosesMemoryDistinction
open Catalog

def words : List String := ["מיד", "(ויקרא", "י,", "כ)", "וישמע", "משה", "וייטב", "בעיניו", "הודה", "ולא", "בוש", "משה", "לומר", "לא", "שמעתי", "אלא", "אמר", "שמעתי", "ושכחתי"]

abbrev presentMemory (heard forgotten : Bool) := heard && !forgotten

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 5).take 1 = ["משה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 8).take 4 = ["הודה", "ולא", "בוש", "משה"] ∧
     (words.drop 17).take 2 = ["שמעתי", "ושכחתי"]) ∧
    (presentMemory true f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 13).take 6 = ["לא", "שמעתי", "אלא", "אמר", "שמעתי", "ושכחתי"]) ∧
    (presentMemory false f = presentMemory true true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MosesMemoryDistinction
