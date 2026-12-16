import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26a:12. The proposed practice is to convene study at his door. The first stage records the inference before criticism. The stated concern defeats the proposed inference. No claim about the outcome of illness is assumed. -/
namespace Talmud.TheAcademyAtTheSickScholarsDoor
open Catalog

def words : List String := ["מכאן", "לת\"ח", "שחלה", "שמושיבין", "ישיבה", "על", "פתחו", "ולאו", "מילתא", "היא", "דילמא", "אתי", "לאיגרויי", "ביה", "שטן:"]

abbrev accepted413 (proposal objection : Bool) := proposal && !objection

def inPassage (p : Person) : Bool :=
  if p = «satan» then decide ((words.drop 14).take 1 = ["שטן:"]) else
  false

theorem textualCase  :
    (inPassage «satan» = true ∧
     (words.drop 0).take 7 = ["מכאן", "לת\"ח", "שחלה", "שמושיבין", "ישיבה", "על", "פתחו"]) ∧
    (accepted413 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «satan» = true ∧
     (words.drop 7).take 8 = ["ולאו", "מילתא", "היא", "דילמא", "אתי", "לאיגרויי", "ביה", "שטן:"]) ∧
    (accepted413 p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheAcademyAtTheSickScholarsDoor
