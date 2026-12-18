import VerifiedTalmud.Catalog
/-! 53a:21. The anonymous refinement follows Rav Yehuda’s report of Rav in 53a:20. Encode precision first and mnemonic use second. The two examples change both together. Compare candidate explanations only. No causal inference about either population follows from the two rows. -/
namespace Talmud.PrecisionAndMemoryAidsInJudea
open Catalog

def words : List String := ["מידי", "בקפידא", "תליא", "מילתא", "אלא", "בני", "יהודה", "דדייקי", "לישנא", "ומתנחי", "להו", "סימנא", "נתקיימה", "תורתן", "בידן", "בני", "גליל", "דלא", "דייקי", "לישנא", "ולא", "מתנחי", "להו", "סימנא", "לא", "נתקיימה", "תורתן", "בידם"]

abbrev matches1648 (f : Bool → Bool → Bool) := f true true = true ∧ f false false = false
def inPassage (p : Person) : Bool := [«rav-yehudah-b-yechezkel»,«rav»].contains p

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 10 = ["בני", "יהודה", "דדייקי", "לישנא", "ומתנחי", "להו", "סימנא", "נתקיימה", "תורתן", "בידן"] ∧
     (words.drop 15).take 13 = ["בני", "גליל", "דלא", "דייקי", "לישנא", "ולא", "מתנחי", "להו", "סימנא", "לא", "נתקיימה", "תורתן", "בידם"]) ∧
    (matches1648 (fun a b => a && b) ∧ matches1648 (fun a b => a || b)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["מידי", "בקפידא", "תליא", "מילתא"]) ∧
    ((p && m) ≠ (p || m) ↔ p ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.PrecisionAndMemoryAidsInJudea
