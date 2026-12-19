import VerifiedTalmud.Catalog
/-! 8a:9. Raised. Objection. -/
namespace Talmud.HeObjected
open Catalog

def words : List String := ["איתיביה"]

abbrev objected4533 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איתיביה"]) ∧
    (objected4533 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["איתיביה"]) ∧
    (objected4533 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeObjected
