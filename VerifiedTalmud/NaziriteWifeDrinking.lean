import VerifiedTalmud.Catalog
/-! 82b:4. Yes. Drinking wine. -/
namespace Talmud.NaziriteWifeDrinking
open Catalog

def words : List String := ["איתיביה", "האשה", "שנדרה", "בנזיר", "והיתה", "שותה", "יין", "ומטמאה", "למתים"]

abbrev objected4522 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איתיביה"]) ∧
    (objected4522 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["האשה", "שנדרה", "בנזיר", "והיתה", "שותה", "יין"]) ∧
    (objected4522 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteWifeDrinking
