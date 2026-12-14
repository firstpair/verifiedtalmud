import VerifiedTalmud.Catalog
/-! 28b:15. The first flag selects Rabbi Yose’s view. The second marks the stepson, and false marks the brother-in-law. On this proposed reading Rabbi Yose exactly reverses the first view. -/
namespace Talmud.StepsonAndBrotherInLaw
open Catalog

def words : List String := ["ואלא", "הכי", "קאמר", "חורגו", "לבדו", "אבל", "גיסו", "הוא", "ובנו", "וחתנו", "ואתא", "ר'", "יוסי", "למימר", "גיסו", "לבדו", "אבל", "חורגו", "הוא", "ובנו", "וחתנו"]

abbrev extended (yose stepson : Bool) := yose == stepson

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 1 = ["יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 7 = ["חורגו", "לבדו", "אבל", "גיסו", "הוא", "ובנו", "וחתנו"]) ∧
    (extended false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 14).take 7 = ["גיסו", "לבדו", "אבל", "חורגו", "הוא", "ובנו", "וחתנו"]) ∧
    (extended y s ≠ extended (!y) s) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases s <;> decide

end Talmud.StepsonAndBrotherInLaw
