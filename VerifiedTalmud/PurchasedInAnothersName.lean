import VerifiedTalmud.Catalog
/-! 102b:15. The flag says whether he set the condition. Compelled. -/
namespace Talmud.PurchasedInAnothersName
open Catalog

def words : List String := ["תנו", "רבנן", "הלוקח", "שדה", "בשם", "חבירו", "אין", "כופין", "אותו", "למכור", "ואם", "אמר", "לו", "על", "מנת", "כופין", "אותו", "למכור"]

abbrev compelled3073 (condition : Bool) : Bool := condition

theorem textualCase  :
    ((words.drop 2).take 8 = ["הלוקח", "שדה", "בשם", "חבירו", "אין", "כופין", "אותו", "למכור"]) ∧
    (compelled3073 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["ואם", "אמר", "לו", "על", "מנת", "כופין", "אותו", "למכור"]) ∧
    (compelled3073 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurchasedInAnothersName
