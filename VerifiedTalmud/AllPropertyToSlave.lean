import VerifiedTalmud.Catalog
/-! 150b:4. The flag says whether land retained; free. Not free. -/
namespace Talmud.AllPropertyToSlave
open Catalog

def words : List String := ["עבדו", "דתנן", "הכותב", "כל", "נכסיו", "לעבדו", "יצא", "בן", "חורין", "שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "בן", "חורין"]

abbrev free5134 (retained : Bool) : Bool := !retained

theorem textualCase  :
    ((words.drop 2).take 7 = ["הכותב", "כל", "נכסיו", "לעבדו", "יצא", "בן", "חורין"]) ∧
    (free5134 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["שייר", "קרקע", "כל", "שהוא", "לא", "יצא", "בן", "חורין"]) ∧
    (free5134 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllPropertyToSlave
