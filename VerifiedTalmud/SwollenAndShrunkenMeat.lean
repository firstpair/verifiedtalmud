import VerifiedTalmud.Catalog
/-! 54a:7. Measured. As they are. -/
namespace Talmud.SwollenAndShrunkenMeat
open Catalog

def words : List String := ["תנן", "התם", "בשר", "העגל", "שנתפח", "ובשר", "זקנה", "שנתמעך", "משתערין", "לכמות", "שהן"]

abbrev asIs3787 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 6 = ["בשר", "העגל", "שנתפח", "ובשר", "זקנה", "שנתמעך"]) ∧
    (asIs3787 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["משתערין", "לכמות", "שהן"]) ∧
    (asIs3787 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwollenAndShrunkenMeat
