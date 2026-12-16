import VerifiedTalmud.Catalog
/-! 7b:16. The sentence continues on 8a with study as hard as iron. Formalize the explanation that this points to disorganized knowledge of the Mishna. The continuation associates prior organization with avoiding this difficulty. This is the contrapositive of the diagnostic implication in the teaching. -/
namespace Talmud.ReishLakishOnDisorderedStudy
open Catalog

def words : List String := ["ריש", "לקיש", "אמר", "אם", "ראית", "תלמיד"]

abbrev diagnosis296 (hard organized : Bool) := hard = true → organized = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["ריש", "לקיש", "אמר", "אם", "ראית", "תלמיד"]) ∧
    (diagnosis296 true o ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 3 = ["אם", "ראית", "תלמיד"]) ∧
    (diagnosis296 h true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ReishLakishOnDisorderedStudy
