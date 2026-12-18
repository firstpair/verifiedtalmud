import VerifiedTalmud.Catalog
/-! 82a:4. The flag says whether the slaughter was before the heifer’s descent. Before descent and after. -/
namespace Talmud.BeforeOrAfterDescent
open Catalog

def words : List String := ["ואם", "איתא", "לישני", "כאן", "קודם", "ירידה", "כאן", "לאחר", "ירידה"]

abbrev liable2912 (beforeDescent : Bool) : Bool := beforeDescent

theorem textualCase  :
    ((words.drop 0).take 3 = ["ואם", "איתא", "לישני"]) ∧
    (liable2912 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 6 = ["כאן", "קודם", "ירידה", "כאן", "לאחר", "ירידה"]) ∧
    (liable2912 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforeOrAfterDescent
