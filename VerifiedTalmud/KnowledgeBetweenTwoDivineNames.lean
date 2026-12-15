import VerifiedTalmud.Catalog
/-! 92a:10. Read as though as an analogy between knowledge and the Temple, retaining different central terms. Abstract the divine designations to a common label and compare only the enclosing positions. -/
namespace Talmud.KnowledgeBetweenTwoDivineNames
open Catalog

def words : List String := ["ואמר", "ר'", "אלעזר", "כל", "אדם", "שיש", "בו", "דעה", "כאילו", "נבנה", "בית", "המקדש", "בימיו", "שזה", "ניתן", "בין", "שתי", "אותיות", "וזה", "ניתן", "בין", "שתי", "אותיות"]

abbrev frame (subject : String) := ["Name", subject, "Name"]
abbrev outside (xs : List String) := (xs.head?, xs.getLast?)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 10 = ["כל", "אדם", "שיש", "בו", "דעה", "כאילו", "נבנה", "בית", "המקדש", "בימיו"]) ∧
    (frame "knowledge" ≠ frame "Temple") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 10 = ["שזה", "ניתן", "בין", "שתי", "אותיות", "וזה", "ניתן", "בין", "שתי", "אותיות"]) ∧
    (outside (frame "knowledge") = outside (frame "Temple") ∧ outside (frame "Temple") = (some "Name", some "Name")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KnowledgeBetweenTwoDivineNames
