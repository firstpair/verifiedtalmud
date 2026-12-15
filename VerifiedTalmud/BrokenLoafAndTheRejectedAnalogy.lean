import VerifiedTalmud.Catalog
/-! 37b:1. Hold other qualifications fixed and test only the requirement of one whole loaf. Compare counting partly baking as breakage with rejecting that analogy. -/
namespace Talmud.BrokenLoafAndTheRejectedAnalogy
open Catalog

def words : List String := ["אחד", "מכל", "קרבן", "אחד", "שלא", "יטול", "פרוס", "והכא", "כמאן", "דפריסא", "דמיא", "קמ\"ל"]

abbrev passes (broken partly equate : Bool) := !(broken || (partly && equate))

theorem textualCase (p e : Bool) :
    ((words.drop 3).take 4 = ["אחד", "שלא", "יטול", "פרוס"]) ∧
    (passes true p e = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

theorem consequence (b p : Bool) :
    ((words.drop 7).take 5 = ["והכא", "כמאן", "דפריסא", "דמיא", "קמ\"ל"]) ∧
    (passes b p true ≠ passes b p false ↔ b = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases p <;> decide

end Talmud.BrokenLoafAndTheRejectedAnalogy
